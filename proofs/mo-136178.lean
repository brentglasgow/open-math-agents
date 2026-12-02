import OMAStatements.S_mo_136178

/-!
# Rejects of injective modules
Credit: @brentglasgow.

A map from R into a module is determined by the image of 1. The forward
implication separates a nonzero element of R/I by a map to E and extends
that map across the injective hull embedding. Essentiality forces the
ideal to annihilate the whole hull. The reverse implication uses the hull
itself as the injective module.
-/

theorem OMA.solution : type_of% @OMA.S_mo_136178.main := by
  classical
  intro R _ I _ H _ _ _ j hj hessential
  constructor
  · rintro ⟨E, hEAdd, hEModule, hEInjective, hI⟩
    letI := hEAdd
    letI := hEModule
    letI := hEInjective
    have hann : ∀ a : R, a ∈ I → ∀ z : E, a • z = 0 := by
      intro a ha z
      simpa using (hI a).mp ha (LinearMap.toSpanSingleton R E z)
    intro a ha x
    by_contra hax
    obtain ⟨r, q, hrq, hjq⟩ := hessential (a • x) hax
    obtain ⟨b, hb⟩ := I.mkQ_surjective q
    have hbI : b ∉ I := by
      intro hbin
      have hq : q = 0 := by
        rw [← hb]
        exact (Submodule.Quotient.mk_eq_zero I).mpr hbin
      exact hjq (by simp [hq])
    have hsep : ∃ f : R →ₗ[R] E, f b ≠ 0 := by
      by_contra h
      push_neg at h
      exact hbI ((hI b).mpr h)
    obtain ⟨f, hfb⟩ := hsep
    have hkill : I ≤ LinearMap.ker f := by
      intro c hc
      exact (hI c).mp hc f
    let fbar : (R ⧸ I) →ₗ[R] E := I.liftQ f hkill
    have hfq : fbar q ≠ 0 := by
      rw [← hb]
      exact hfb
    obtain ⟨g, hg⟩ := Module.Injective.out (R := R) (Q := E) j hj fbar
    apply hfq
    rw [← hg q, ← hrq, map_smul, map_smul, hann a ha, smul_zero]
  · intro hann
    refine ⟨H, inferInstance, inferInstance, inferInstance, ?_⟩
    intro a
    constructor
    · intro ha f
      have heval : f a = a • f 1 := by
        simpa using f.map_smul a (1 : R)
      rw [heval]
      exact hann a ha (f 1)
    · intro h
      apply (Submodule.Quotient.mk_eq_zero I).mp
      apply hj
      simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, map_zero] using h (j.comp I.mkQ)