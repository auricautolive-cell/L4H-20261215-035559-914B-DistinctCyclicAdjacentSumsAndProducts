import Target

private def zigValue (n k : ℕ) : ℕ :=
  if k < (n + 1) / 2 then 2 * k else 2 * (n - 1 - k) + 1

private theorem zigValue_lt (n k : ℕ) (hk : k < n) : zigValue n k < n := by
  unfold zigValue
  split <;> omega

private def zigMap (n : ℕ) (k : Fin n) : Fin n :=
  ⟨zigValue n k, zigValue_lt n k k.isLt⟩

private theorem zigMap_inj (n : ℕ) : Function.Injective (zigMap n) := by
  intro i j hij
  apply Fin.ext
  have h : zigValue n i = zigValue n j := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  unfold zigValue at h
  split at h <;> split at h <;> omega

private noncomputable def zig (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (zigMap n) (Finite.injective_iff_bijective.mp (zigMap_inj n))

private def lo (n : ℕ) (k : Fin n) : ℕ :=
  min (zigValue n k) (zigValue n (finRotate n k))

private def hi (n : ℕ) (k : Fin n) : ℕ :=
  max (zigValue n k) (zigValue n (finRotate n k))

private theorem rotate_val {n : ℕ} (k : Fin n) :
    (finRotate n k).val = if k.val + 1 < n then k.val + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    by_cases h : k = Fin.last n
    · subst k
      simp
    · rw [coe_finRotate_of_ne_last h, ite_eq_left (Nat.succ_lt_succ (Fin.val_lt_last h))]

private theorem edge_form {n : ℕ} (hn : 2 < n) (k : Fin n) :
    (lo n k = 0 ∧ hi n k = 1) ∨
    lo n k + 2 = hi n k ∨
    (lo n k + 1 = hi n k ∧ hi n k + 1 = n) := by
  have hk := k.isLt
  unfold lo hi zigValue
  rw [rotate_val]
  split_ifs <;> omega

private theorem no_double_rotate {n : ℕ} (hn : 2 < n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro eq
  have h : (finRotate n (finRotate n i)).val = i.val := congrArg Fin.val eq
  have bound := i.isLt
  rw [rotate_val (finRotate n i), rotate_val i] at h
  split_ifs at h <;> omega

private theorem unordered_edge_injective {n : ℕ} (hn : 2 < n)
    {i j : Fin n} (hlo : lo n i = lo n j) (hhi : hi n i = hi n j) : i = j := by
  unfold lo at hlo
  unfold hi at hhi
  have hv : ∀ (a b : Fin n), zigValue n a = zigValue n b → a = b :=
    fun a b h => zigMap_inj n (Fin.ext h)
  have ho (a b c d : ℕ) (hl : min a b = min c d) (hh : max a b = max c d) :
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by omega
  rcases ho _ _ _ _ hlo hhi with he | he
  · exact hv _ _ he.1
  · have h₁ := hv _ _ he.1
    have h₂ := hv _ _ he.2
    exact (no_double_rotate hn j (h₁ ▸ h₂)).elim

private theorem ordered_edges {n : ℕ} (hn : 2 < n) {i j : Fin n} (h : lo n i < lo n j) :
    hi n i ≤ hi n j := by
  have hi := edge_form hn i
  have hj := edge_form hn j
  omega


theorem sun_sums_products_one_sign (A : Finset ℝ) (hn : 2 < A.card)
    (sameSign : (∀ x ∈ A, 0 < x) ∨ (∀ x ∈ A, x < 0)) :
    ∃ a : Fin A.card ≃ {x : ℝ // x ∈ A},
      (Function.Injective fun i : Fin A.card => (a i).val + (a (finRotate A.card i)).val) ∧
      (Function.Injective fun i : Fin A.card => (a i).val * (a (finRotate A.card i)).val) := by
  let ordered := A.orderIsoOfFin rfl
  let a := (zig A.card).trans ordered.toEquiv
  let value (k : ℕ) : ℝ := if hk : k < A.card then (ordered ⟨k, hk⟩).val else 0
  have in_A {k : ℕ} (hk : k < A.card) : value k ∈ A := by
    simpa only [value, dite_eq_left hk] using (ordered ⟨k, hk⟩).property
  have strictly_increasing {i j : ℕ} (hj : j < A.card) (h : i < j) :
      value i < value j := by
    have hi := h.trans hj
    simp only [value, dite_eq_left hi, dite_eq_left hj]
    exact ordered.strictMono (show (⟨i, hi⟩ : Fin A.card) < ⟨j, hj⟩ from h)
  have weakly_increasing {i j : ℕ} (hj : j < A.card) (h : i ≤ j) :
      value i ≤ value j := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (strictly_increasing hj h).le
  have upper_bound (i : Fin A.card) : hi A.card i < A.card := by
    exact max_lt (zigValue_lt _ _ i.isLt) (zigValue_lt _ _ (finRotate A.card i).isLt)
  have lower_bound (i : Fin A.card) : lo A.card i < A.card := by
    have h := min_le_max (a := zigValue A.card i) (b := zigValue A.card (finRotate A.card i))
    exact h.trans_lt (upper_bound i)
  have apply_value (i : Fin A.card) : (a i).val = value (zigValue A.card i) := by
    simp [a, zig, zigMap, value, zigValue_lt _ _ i.isLt]
  have measures (i : Fin A.card) :
      (a i).val + (a (finRotate A.card i)).val = value (lo A.card i) + value (hi A.card i) ∧
      (a i).val * (a (finRotate A.card i)).val = value (lo A.card i) * value (hi A.card i) := by
    simp only [apply_value, lo, hi]
    rcases le_total (zigValue A.card i) (zigValue A.card (finRotate A.card i)) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨rfl, rfl⟩
    · rw [min_eq_right h, max_eq_left h, add_comm, mul_comm]
      exact ⟨rfl, rfl⟩
  have compare {i j : Fin A.card} (hne : i ≠ j)
      (hlo : lo A.card i ≤ lo A.card j) (hhi : hi A.card i ≤ hi A.card j) :
      (a i).val + (a (finRotate A.card i)).val < (a j).val + (a (finRotate A.card j)).val ∧
      (a i).val * (a (finRotate A.card i)).val ≠ (a j).val * (a (finRotate A.card j)).val := by
    have hweak1 := weakly_increasing (lower_bound j) hlo
    have hweak2 := weakly_increasing (upper_bound j) hhi
    have hstrict : value (lo A.card i) < value (lo A.card j) ∨
        value (hi A.card i) < value (hi A.card j) := by
      rcases hlo.eq_or_lt with hlo' | hlo'
      · rcases hhi.eq_or_lt with hhi' | hhi'
        · exact (hne (unordered_edge_injective hn hlo' hhi')).elim
        · exact Or.inr (strictly_increasing (upper_bound j) hhi')
      · exact Or.inl (strictly_increasing (lower_bound j) hlo')
    rw [(measures i).1, (measures j).1, (measures i).2, (measures j).2]
    constructor
    · rcases hstrict with h | h
      · exact add_lt_add_of_lt_of_le h hweak2
      · exact add_lt_add_of_le_of_lt hweak1 h
    · rcases sameSign with positive | negative
      · have p₁ := positive _ (in_A (lower_bound i))
        have p₂ := positive _ (in_A (upper_bound j))
        rcases hstrict with h | h
        · exact ((mul_le_mul_of_nonneg_left hweak2 p₁.le).trans_lt
            (mul_lt_mul_of_pos_right h p₂)).ne
        · exact ((mul_lt_mul_of_pos_left h p₁).trans_le
            (mul_le_mul_of_nonneg_right hweak1 p₂.le)).ne
      · have p₁ := negative _ (in_A (lower_bound i))
        have p₂ := negative _ (in_A (upper_bound j))
        rcases hstrict with h | h
        · exact ((mul_lt_mul_of_neg_right h p₂).trans_le
            (mul_le_mul_of_nonpos_left hweak2 p₁.le)).ne'
        · exact ((mul_le_mul_of_nonpos_right hweak1 p₂.le).trans_lt
            (mul_lt_mul_of_neg_left h p₁)).ne'
  have edge_order (i j : Fin A.card) :
      (lo A.card i ≤ lo A.card j ∧ hi A.card i ≤ hi A.card j) ∨
      (lo A.card j ≤ lo A.card i ∧ hi A.card j ≤ hi A.card i) := by
    rcases lt_trichotomy (lo A.card i) (lo A.card j) with h | h | h
    · exact Or.inl ⟨h.le, ordered_edges hn h⟩
    · rcases le_total (hi A.card i) (hi A.card j) with h' | h'
      · exact Or.inl ⟨h.le, h'⟩
      · exact Or.inr ⟨h.ge, h'⟩
    · exact Or.inr ⟨h.le, ordered_edges hn h⟩
  refine ⟨a, ?_, ?_⟩
  · intro i j he
    by_contra hnij
    rcases edge_order i j with h | h
    · exact (compare hnij h.1 h.2).1.ne he
    · exact (compare (Ne.symm hnij) h.1 h.2).1.ne he.symm
  · intro i j he
    by_contra hnij
    rcases edge_order i j with h | h
    · exact (compare hnij h.1 h.2).2 he
    · exact (compare (Ne.symm hnij) h.1 h.2).2 he.symm

#print axioms sun_sums_products_one_sign
