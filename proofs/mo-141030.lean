import OMAStatements.S_mo_141030

/-!
Credit: @brentglasgow.
No monicity or degree constraint is imposed. The polynomials 1 and
1 - pi * X are congruent modulo pi and the first has discriminant 1.
Their quotients cannot be isomorphic: the first is zero, whereas the
second maps to the fraction field by sending X to the inverse of pi.
-/

open Polynomial OMA.S_mo_141030

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141030.main) := by
  intro h
  let S := PowerSeries ℚ
  let K := FractionRing S
  let t : S := PowerSeries.X
  let p : S[X] := C 1
  let q : S[X] := 1 - C t * X
  have hdisc : p.discr = 1 := discr_C 1
  have hdiv : C (p.discr ^ 2 * PowerSeries.X) ∣ q - p := by
    refine ⟨-X, ?_⟩
    rw [hdisc]
    simp only [q, p, one_pow, one_mul, C_1, t]
    ring
  obtain ⟨e⟩ := h.2 ℚ p q hdiv
  have hpzero : (1 : Q p) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {p}) (1 : S[X]) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp [p])
  have hqzero : (1 : Q q) = 0 := by
    simpa only [map_one, map_zero] using congrArg e hpzero
  have ht : algebraMap S K t ≠ 0 := by
    intro ht
    have hz : t = 0 := (IsFractionRing.injective S K) (ht.trans (map_zero _).symm)
    exact PowerSeries.X_ne_zero hz
  let φ : S[X] →+* K := eval₂RingHom (algebraMap S K) (algebraMap S K t)⁻¹
  have hφq : φ q = 0 := by
    simp only [φ, q, coe_eval₂RingHom, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X]
    rw [mul_inv_cancel₀ ht, sub_self]
  have hkill : ∀ r : S[X], r ∈ Ideal.span {q} → φ r = 0 := by
    have hle : Ideal.span {q} ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      intro r hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      exact hφq
    exact fun r hr => hle hr
  let ψ : Q q →+* K := Ideal.Quotient.lift _ φ hkill
  have he := congrArg ψ hqzero
  simpa only [map_one, map_zero, one_ne_zero] using he
