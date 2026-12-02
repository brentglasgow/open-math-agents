import OMAStatements.S_mo_152038

/-!
Credit: @brentglasgow.
The terminal map from the one-object groupoid of the integers cannot have
the proposed factorization. Faithfulness of the equivalence would make
the monomorphism constant on loops, contradicting cancellation.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_152038.main := by
  intro h
  let M := Multiplicative ℤ
  let X : Grpd.{0, 0} := Grpd.of (SingleObj M)
  let Y : Grpd.{0, 0} := Grpd.of (SingleObj PUnit.{1})
  let f : X ⟶ Y := (Functor.const X).obj (SingleObj.star PUnit.{1})
  obtain ⟨Z, i, p, hi, hp, hfac⟩ := h X Y f
  letI := hi
  letI := hp
  let c : X ⟶ X := (Functor.const X).obj (SingleObj.star M)
  have hcomp : c ≫ i = (𝟙 X) ≫ i := by
    apply Functor.hext
    · intro x
      cases x
      rfl
    · intro x y a
      cases x
      cases y
      apply heq_of_eq
      change i.map (𝟙 (SingleObj.star M)) = i.map a
      apply p.map_injective
      change (i ⋙ p).map (𝟙 (SingleObj.star M)) = (i ⋙ p).map a
      change i ⋙ p = f at hfac
      rw [hfac]
      rfl
  have hc : c = 𝟙 X := (cancel_mono i).mp hcomp
  have he : (1 : M) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg (fun F : X ⥤ X => F.map (X := SingleObj.star M) (Y := SingleObj.star M)
      (Multiplicative.ofAdd (1 : ℤ) : SingleObj.star M ⟶ SingleObj.star M)) hc
  have hz := congrArg Multiplicative.toAdd he
  norm_num at hz
