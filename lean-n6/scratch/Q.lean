import Mathlib

theorem quad_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : κ → ℝ)
    (K : ι → ι → ℝ) :
    ∑ u, ∑ u', (∑ r, A u r * x r) * (∑ r', A u' r' * x r') * K u u' =
      ∑ r, ∑ r', (∑ u, ∑ u', A u r * A u' r' * K u u') * x r * x r' := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1),
    fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun p => by simp; ring

theorem cubic_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : κ → ℝ)
    (K : ι → ι → ι → ℝ) :
    ∑ u, ∑ u', ∑ u'', (∑ r, A u r * x r) * (∑ r', A u' r' * x r') * (∑ r'', A u'' r'' * x r'') *
        K u u' u'' =
      ∑ r, ∑ r', ∑ r'', (∑ u, ∑ u', ∑ u'', A u r * A u' r' * A u'' r'' * K u u' u'') * x r * x r' * x r'' := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.1),
    fun q => (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩
    _ _ fun p => by simp; ring

theorem lin_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (x : κ → ℝ)
    (K : ι → ℝ) :
    ∑ u, (∑ r, A u r * x r) * K u = ∑ r, (∑ u, A u r * K u) * x r := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
