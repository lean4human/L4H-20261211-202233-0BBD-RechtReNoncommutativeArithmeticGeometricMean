import Target

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

private abbrev Vec := Fin 5 → ℝ
private abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

private def ones : Vec := fun _ => 1

private noncomputable def offset (i : Fin 5) : Vec :=
  fun j => if j = i then 2 / 5 else -1 / 10

private noncomputable def matrices (i : Fin 5) : Mat :=
  1 + vecMulVec ones (offset i) + vecMulVec (offset i) ones

private theorem ones_dot : ones ⬝ᵥ ones = 5 := by
  norm_num [dotProduct, ones, Fin.sum_univ_succ]

private theorem ones_dot_offset (i : Fin 5) : ones ⬝ᵥ offset i = 0 := by
  fin_cases i <;> norm_num [dotProduct, ones, offset, Fin.sum_univ_succ]

private theorem offset_dot_ne {i j : Fin 5} (h : i ≠ j) :
    offset i ⬝ᵥ offset j = -1 / 20 := by
  fin_cases i <;> fin_cases j
  all_goals norm_num [dotProduct, offset, Fin.sum_univ_succ] at *

private theorem matrices_sum : ∑ i, matrices i = (5 : ℝ) • (1 : Mat) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [matrices, ones, offset, Matrix.one_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_succ]

-- The first matrix is a weighted sum of rank-one matrices.
private def headVector : Vec := ![6, 1, 1, 1, 1]

private def differences : Fin 6 → Vec :=
  ![![0, 1, -1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 0, -1],
    ![0, 0, 1, -1, 0], ![0, 0, 1, 0, -1], ![0, 0, 0, 1, -1]]

private theorem matrices_zero_decomposition :
    matrices 0 = (1 / 20 : ℝ) • vecMulVec headVector headVector +
      (1 / 4 : ℝ) • ∑ k, vecMulVec (differences k) (differences k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrices, offset, ones, Matrix.one_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_succ, headVector, differences]

private theorem matrices_posSemidef (i : Fin 5) : (matrices i).PosSemidef := by
  have hGram (v : Vec) : (vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  have hBlock : (∑ k, vecMulVec (differences k) (differences k)).PosSemidef := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    repeat first | apply Matrix.PosSemidef.add | apply hGram
  have h0 : (matrices 0).PosSemidef := by
    rw [matrices_zero_decomposition]
    exact ((hGram headVector).smul (by positivity)).add (hBlock.smul (by positivity))
  let swap := Equiv.swap (0 : Fin 5) i
  have hswap (j : Fin 5) : swap j = 0 ↔ j = i := by
    rw [← swap.eq_symm_apply]
    simp [swap]
  have heq : matrices i = (matrices 0).submatrix swap swap := by
    ext j k
    simp [matrices, offset, ones, Matrix.one_apply, Matrix.vecMulVec_apply, hswap,
      swap.injective.eq_iff]
  rw [heq]
  exact h0.submatrix swap

private theorem matrices_action (i : Fin 5) (w : Vec) :
    matrices i *ᵥ w = w + (offset i ⬝ᵥ w) • ones + (ones ⬝ᵥ w) • offset i := by
  simp only [matrices, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

-- Track the dot products with the all-ones vector and any unused offset.
private noncomputable def moments : ℕ → ℝ × ℝ
  | 0 => (5, 0)
  | n + 1 => ((moments n).1 + 5 * (moments n).2, (moments n).2 - (moments n).1 / 20)

private theorem product_moments (xs : List (Fin 5)) (h : xs.Nodup) :
    let w := (xs.map matrices).prod *ᵥ ones
    ones ⬝ᵥ w = (moments xs.length).1 ∧
      ∀ j ∉ xs, offset j ⬝ᵥ w = (moments xs.length).2 := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec, List.length_nil, moments]
      exact ⟨ones_dot, fun j _ => by rw [dotProduct_comm, ones_dot_offset]⟩
  | cons i xs ih =>
      obtain ⟨hi, hm⟩ := List.nodup_cons.mp h
      rcases ih hm with ⟨hu, hv⟩
      dsimp at hu hv ⊢
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, matrices_action]
      simp only [moments]
      constructor
      · rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
            ones_dot, ones_dot_offset, hu, hv i hi]
        ring
      · intro j hj
        have hji : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
        have hj' : j ∉ xs := fun hx => hj (List.mem_cons_of_mem _ hx)
        rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
            dotProduct_comm (offset j) ones, ones_dot_offset, offset_dot_ne hji,
            hu, hv i hi, hv j hj']
        ring

private theorem without_product_rayleigh (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    ones ⬝ᵥ (rechtReOrderedProduct matrices f *ᵥ ones) = -95 / 16 := by
  let xs := List.ofFn f
  have hlen : xs.length = 5 := List.length_ofFn
  have hm := (product_moments xs (List.nodup_ofFn.mpr hf)).1
  rw [hlen] at hm
  rw [rechtReOrderedProduct, List.ofFn_comp']
  change ones ⬝ᵥ ((xs.map matrices).prod *ᵥ ones) = -95 / 16
  rw [hm]
  norm_num [moments]

private theorem injective_count :
    (Finset.univ.filter (fun f : Fin 5 → Fin 5 => Function.Injective f)).card = 120 := by
  classical
  let e : Equiv.Perm (Fin 5) ≃ {f : Fin 5 → Fin 5 // Function.Injective f} :=
    { toFun := fun p => ⟨p, p.injective⟩
      invFun := fun f => Equiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2)
      left_inv := fun p => Equiv.ext fun _ => rfl
      right_inv := fun f => Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_perm]
  decide

private theorem without_rayleigh :
    ones ⬝ᵥ ((rechtReWithoutReplacementMean matrices 5) *ᵥ ones) = -95 / 16 := by
  classical
  rw [rechtReWithoutReplacementMean, Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec,
      dotProduct_sum]
  have hterm (f : Fin 5 → Fin 5) :
      ones ⬝ᵥ ((if Function.Injective f then
        rechtReOrderedProduct matrices f else 0) *ᵥ ones) =
        if Function.Injective f then (-95 / 16 : ℝ) else 0 := by
    split_ifs with hf
    · exact without_product_rayleigh f hf
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, injective_count]
  norm_num

private theorem all_products_sum (k : ℕ) :
    ∑ f : Fin k → Fin 5, rechtReOrderedProduct matrices f = (∑ i, matrices i) ^ k := by
  classical
  induction k with
  | zero => simp [rechtReOrderedProduct]
  | succ k ih =>
      let e := Fin.consEquiv (fun _ : Fin (k + 1) => Fin 5)
      calc
        _ = ∑ p : Fin 5 × (Fin k → Fin 5), rechtReOrderedProduct matrices (e p) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ i, ∑ f : Fin k → Fin 5, matrices i * rechtReOrderedProduct matrices f := by
          rw [Fintype.sum_prod_type]
          simp [e, rechtReOrderedProduct, List.ofFn_succ, Fin.consEquiv]
        _ = _ := by
          simp only [← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

private theorem with_mean :
    rechtReWithReplacementMean matrices 5 = (1 : Mat) := by
  rw [rechtReWithReplacementMean, all_products_sum, matrices_sum, smul_pow]
  norm_num [smul_smul]

private theorem without_norm : (19 / 16 : ℝ) ≤ ‖rechtReWithoutReplacementMean matrices 5‖ := by
  let M := rechtReWithoutReplacementMean matrices 5
  let u := (EuclideanSpace.equiv (Fin 5) ℝ).symm ones
  let w := (EuclideanSpace.equiv (Fin 5) ℝ).symm (M *ᵥ ones)
  have hw : ‖w‖ ≤ ‖M‖ * ‖u‖ := M.l2_opNorm_mulVec u
  have hd : inner ℝ u w = -95 / 16 := by
    simpa [u, w, M, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using without_rayleigh
  have hu : ‖u‖ ^ 2 = 5 := by
    norm_num [u, EuclideanSpace.real_norm_sq_eq, ones, Fin.sum_univ_succ]
  have hb := abs_real_inner_le_norm u w
  rw [hd] at hb
  have final := hb.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [mul_left_comm, ← pow_two, hu] at final
  norm_num at final
  linarith

/-- The five-dimensional counterexample of De Sa, using the all-ones direction. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h' := h 5 5 5 matrices (by decide) (by decide) (by decide) matrices_posSemidef
  rw [with_mean, norm_one] at h'
  linarith [without_norm]
