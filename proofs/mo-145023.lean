import OMAStatements.S_mo_145023

/-!
Credit: @brentglasgow.
Right translation preserves the span of products and the covariance condition.
Locally constant factors can be replaced by their values near each point.
This proves the abstract function-space properties stated in the target.
-/

open Filter Topology OMA.S_mo_145023

theorem OMA.solution : type_of% @OMA.S_mo_145023.main := by
  classical
  intro G E T _ _ _ _ _ A hA B q χ ψ
  let W := indLalg A B q χ ψ
  have htrans : ∀ (g : G) (f : G → E), f ∈ W → (fun x => f (x * g)) ∈ W := by
    intro g f hf
    constructor
    · change (fun x => f (x * g)) ∈ algSmooth A
      have hfspan : f ∈ algSmooth A := hf.1
      clear hf
      induction hfspan using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨a, ha, s, hs, rfl⟩ := hf
        apply Submodule.subset_span
        exact ⟨(fun x => a (x * g)), hA a ha g,
          (fun x => s (x * g)), hs.comp_continuous (continuous_id.mul_const g), rfl⟩
      | zero => exact (algSmooth A).zero_mem
      | add f k _ _ hf hk => exact (algSmooth A).add_mem hf hk
      | smul c f _ hf => exact (algSmooth A).smul_mem c hf
    · intro b x
      simpa only [mul_assoc] using hf.2 b (x * g)
  let act : G → Module.End E W := fun g =>
    { toFun := fun f => ⟨(fun x => f.val (x * g)), htrans g f.val f.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let ρ : Representation E G W :=
    { toFun := act
      map_one' := by
        ext f x
        change f.val (x * 1) = f.val x
        rw [mul_one]
      map_mul' := by
        intro g h
        ext f x
        change f.val (x * (g * h)) = f.val ((x * g) * h)
        rw [mul_assoc] }
  refine ⟨⟨ρ, ?_⟩, ?_, ?_⟩
  · intros; rfl
  · intro f hf x
    have hfspan : f ∈ algSmooth A := hf.1
    clear hf
    induction hfspan using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, ha, s, hs, rfl⟩ := hf
      refine ⟨(s x) • a, A.smul_mem ha _, ?_⟩
      filter_upwards [hs.eventually_eq x] with y hy
      change a y * s y = s x * a y
      rw [hy, mul_comm]
    | zero => exact ⟨0, A.zero_mem, Filter.EventuallyEq.rfl⟩
    | add f k _ _ hf hk =>
      obtain ⟨a, ha, hfa⟩ := hf
      obtain ⟨b, hb, hkb⟩ := hk
      exact ⟨a + b, A.add_mem ha hb, hfa.add hkb⟩
    | smul c f _ hf =>
      obtain ⟨a, ha, hfa⟩ := hf
      refine ⟨c • a, A.smul_mem ha c, ?_⟩
      filter_upwards [hfa] with y hy
      change c * f y = c * a y
      rw [hy]
  · intro s hs hslc a ha haA
    constructor
    · exact Submodule.subset_span ⟨a, haA, s, hslc, rfl⟩
    · intro b x
      change a (b.val * x) * s (b.val * x) = _
      rw [ha b x, hs b x]
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, Units.val_mul, Pi.mul_apply]
      ring
