import Mathlib

namespace F2tAux

/-- Explicit enumeration of `Fin 3 → Bool`. -/
def e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Three-step cubic cancellation in characteristic two. -/
lemma cubic (R : Type) [CommRing R] [CharP R 2] (u x1 x2 x3 : R) :
    ∑ ε : Fin 3 → Bool, (u + (if ε 0 then x1 else 0) + (if ε 1 then x2 else 0) +
      (if ε 2 then x3 else 0)) ^ 3 = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [← e3.symm.sum_comp]
  simp [e3, Fintype.sum_prod_type]
  linear_combination (4 * u ^ 3 + 6 * u ^ 2 * (x1 + x2 + x3) +
    6 * u * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x1 * x2 + x1 * x3 + x2 * x3) +
    2 * (x1 ^ 3 + x2 ^ 3 + x3 ^ 3) +
    3 * (x1 ^ 2 * x2 + x1 ^ 2 * x3 + x2 ^ 2 * x1 + x2 ^ 2 * x3 + x3 ^ 2 * x1 + x3 ^ 2 * x2) +
    3 * x1 * x2 * x3) * h2

/-- Subgroup van der Corput inequality. -/
lemma vdc {V : Type} [AddCommGroup V] [Fintype V] (H : AddSubgroup V) [Fintype H] (f : V → ℝ) :
    (∑ x, f x) ^ 2 * (Fintype.card H : ℝ) ≤
      (Fintype.card V : ℝ) * ∑ y, ∑ h : H, f y * f (y + h.1) := by
  have hT : ∑ y, ∑ h : H, f y * f (y + h.1) = ∑ k : H, ∑ y, f y * f (y + k.1) :=
    Finset.sum_comm
  have h1 : ∀ h : H, ∑ x, f (x + h.1) = ∑ x, f x :=
    fun h => Equiv.sum_comp (Equiv.addRight h.1) f
  have h2 : (Fintype.card H : ℝ) * ∑ x, f x = ∑ x, ∑ h : H, f (x + h.1) := by
    rw [Finset.sum_comm]
    simp only [h1]
    simp
  have h3 : ∑ x, (∑ h : H, f (x + h.1)) ^ 2 =
      (Fintype.card H : ℝ) * ∑ k : H, ∑ y, f y * f (y + k.1) := by
    have e1 : ∀ x, (∑ h : H, f (x + h.1)) ^ 2 = ∑ h : H, ∑ h' : H, f (x + h.1) * f (x + h'.1) := by
      intro x
      rw [sq, Finset.sum_mul_sum]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ h : H, ∑ x, ∑ h' : H, f (x + h.1) * f (x + h'.1) =
        ∑ k : H, ∑ y, f y * f (y + k.1) := by
      intro h
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp (Equiv.addRight h) (fun h' : H => ∑ x, f (x + h.1) * f (x + h'.1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight h.1) (fun y => f y * f (y + k.1))]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight, AddSubgroup.coe_add]
      congr 2
      abel
    simp only [e2]
    simp
  have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun x => ∑ h : H, f (x + h.1))
  rw [← h2, h3, ← hT] at h4
  have hH : (0 : ℝ) < Fintype.card H := by
    have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have h5 : (Fintype.card H : ℝ) * ((∑ x, f x) ^ 2 * (Fintype.card H : ℝ)) ≤
      (Fintype.card H : ℝ) * ((Fintype.card V : ℝ) * ∑ y, ∑ h : H, f y * f (y + h.1)) := by
    have h6 : ((Finset.univ : Finset V).card : ℝ) = (Fintype.card V : ℝ) := by
      simp
    rw [h6] at h4
    nlinarith [h4]
  exact le_of_mul_le_mul_left h5 hH

/-- Pure real-number bookkeeping for three van der Corput steps. -/
lemma chain (A c m X1 Q1 B2 Q2 B3 : ℝ) (hm : 0 < m) (_hc : 0 ≤ c)
    (h1 : A ^ 2 * m ≤ c * X1) (h1' : X1 ^ 2 ≤ m * Q1) (h2 : Q1 * m ≤ c * B2)
    (h2' : B2 ^ 2 ≤ m ^ 2 * Q2) (h3 : Q2 * m ≤ c * B3) :
    A ^ 8 * m ^ 3 ≤ c ^ 7 * B3 := by
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have t : A ^ 4 * m ^ 2 ≤ c ^ 3 * B2 := by
    have s1 : (A ^ 2 * m) ^ 2 ≤ (c * X1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc A ^ 4 * m ^ 2 = (A ^ 2 * m) ^ 2 := by ring
      _ ≤ (c * X1) ^ 2 := s1
      _ = c ^ 2 * X1 ^ 2 := by ring
      _ ≤ c ^ 2 * (m * Q1) := mul_le_mul_of_nonneg_left h1' hc2
      _ = c ^ 2 * (Q1 * m) := by ring
      _ ≤ c ^ 2 * (c * B2) := mul_le_mul_of_nonneg_left h2 hc2
      _ = c ^ 3 * B2 := by ring
  have hc6 : 0 ≤ c ^ 6 := by positivity
  have hm2 : 0 < m ^ 2 := by positivity
  have s2 : (A ^ 4 * m ^ 2) ^ 2 ≤ (c ^ 3 * B2) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
  have u : m ^ 2 * (A ^ 8 * m ^ 3) ≤ m ^ 2 * (c ^ 7 * B3) := by
    calc m ^ 2 * (A ^ 8 * m ^ 3) = (A ^ 4 * m ^ 2) ^ 2 * m := by ring
      _ ≤ (c ^ 3 * B2) ^ 2 * m := mul_le_mul_of_nonneg_right s2 hm.le
      _ = c ^ 6 * B2 ^ 2 * m := by ring
      _ ≤ c ^ 6 * (m ^ 2 * Q2) * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' hc6) hm.le
      _ = c ^ 6 * m ^ 2 * (Q2 * m) := by ring
      _ ≤ c ^ 6 * m ^ 2 * (c * B3) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = m ^ 2 * (c ^ 7 * B3) := by ring
  exact le_of_mul_le_mul_left u hm2

/-- Multiplicative derivative along a subgroup element. -/
def D {V : Type} [AddCommGroup V] (H : AddSubgroup V) (k : H) (g : V → ℝ) : V → ℝ :=
  fun y => g y * g (y + k.1)

lemma vdcD {V : Type} [AddCommGroup V] [Fintype V] (H : AddSubgroup V) [Fintype H] (g : V → ℝ) :
    (∑ x, g x) ^ 2 * (Fintype.card H : ℝ) ≤
      (Fintype.card V : ℝ) * ∑ k : H, ∑ y, D H k g y := by
  have h := vdc H g
  rw [Finset.sum_comm] at h
  exact h

lemma cube_prod {V : Type} [AddCommGroup V] (H : AddSubgroup V) (k1 k2 k3 : H) (f : V → ℝ)
    (x : V) :
    ∏ ε : Fin 3 → Bool, f (x + (if ε 0 then k1.1 else 0) + (if ε 1 then k2.1 else 0) +
      (if ε 2 then k3.1 else 0)) = D H k3 (D H k2 (D H k1 f)) x := by
  rw [← e3.symm.prod_comp]
  simp [e3, Fintype.prod_prod_type, D]
  have a1 : x + k1.1 + k2.1 + k3.1 = x + k3.1 + k2.1 + k1.1 := by abel
  have a2 : x + k1.1 + k2.1 = x + k2.1 + k1.1 := by abel
  have a3 : x + k1.1 + k3.1 = x + k3.1 + k1.1 := by abel
  have a4 : x + k2.1 + k3.1 = x + k3.1 + k2.1 := by abel
  rw [a1, a2, a3, a4]
  ring

/-- Relative three-step Gowers Cauchy-Schwarz inequality along a subgroup. -/
lemma u3 {V : Type} [AddCommGroup V] [Fintype V] (H : AddSubgroup V) [Fintype H] (f : V → ℝ) :
    (|∑ x, f x| / (Fintype.card V : ℝ)) ^ 8 ≤
      (1 / ((Fintype.card V : ℝ) * (Fintype.card H : ℝ) ^ 3)) *
        ∑ k1 : H, ∑ k2 : H, ∑ k3 : H, ∑ x, ∏ ε : Fin 3 → Bool,
          f (x + (if ε 0 then k1.1 else 0) + (if ε 1 then k2.1 else 0) +
            (if ε 2 then k3.1 else 0)) := by
  simp only [cube_prod]
  have hH : (0 : ℝ) < Fintype.card H := by
    have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hV : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have cs : ∀ T : H → ℝ, (∑ k : H, T k) ^ 2 ≤ (Fintype.card H : ℝ) * ∑ k : H, T k ^ 2 := by
    intro T
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset H)) (f := T)
    simpa using h
  have h1 := vdcD H f
  have h1' := cs (fun k1 => ∑ y, D H k1 f y)
  have h2 : (∑ k1 : H, (∑ y, D H k1 f y) ^ 2) * (Fintype.card H : ℝ) ≤
      (Fintype.card V : ℝ) * ∑ k1 : H, ∑ k2 : H, ∑ y, D H k2 (D H k1 f) y := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun k1 _ => vdcD H (D H k1 f)
  have h2' : (∑ k1 : H, ∑ k2 : H, ∑ y, D H k2 (D H k1 f) y) ^ 2 ≤
      (Fintype.card H : ℝ) ^ 2 * ∑ k1 : H, ∑ k2 : H, (∑ y, D H k2 (D H k1 f) y) ^ 2 := by
    refine (cs _).trans ?_
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hH.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k1 _ => cs _
  have h3 : (∑ k1 : H, ∑ k2 : H, (∑ y, D H k2 (D H k1 f) y) ^ 2) * (Fintype.card H : ℝ) ≤
      (Fintype.card V : ℝ) *
        ∑ k1 : H, ∑ k2 : H, ∑ k3 : H, ∑ y, D H k3 (D H k2 (D H k1 f)) y := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun k2 _ => vdcD H (D H k2 (D H k1 f))
  have key := chain _ _ _ _ _ _ _ _ hH hV.le h1 h1' h2 h2' h3
  have habs : |∑ x, f x| ^ 8 = (∑ x, f x) ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [div_pow, habs, div_le_iff₀ (by positivity)]
  have h4 : (∑ x, f x) ^ 8 ≤ (Fintype.card V : ℝ) ^ 7 *
      (∑ k1 : H, ∑ k2 : H, ∑ k3 : H, ∑ y, D H k3 (D H k2 (D H k1 f)) y) /
        (Fintype.card H : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    exact key
  refine h4.trans (le_of_eq ?_)
  field_simp

/-- The kernel-intersection statement. -/
lemma kernel (pa pb a b : Polynomial (ZMod 2)) (ts tu : ℕ) (hco : IsCoprime pa pb)
    (ha : a.natDegree < ts) (hb : b.natDegree < tu)
    (h1 : 2 * ts < pa.natDegree + pb.natDegree) (h2 : 2 * tu + 1 < pa.natDegree + pb.natDegree)
    (da : pa ∣ (a ^ 2 + Polynomial.X * b ^ 2)) (db : pb ∣ (a ^ 2 + Polynomial.X * b ^ 2)) :
    a = 0 ∧ b = 0 := by
  have hD : a ^ 2 + Polynomial.X * b ^ 2 = 0 := by
    by_contra hD
    have hdvd : pa * pb ∣ a ^ 2 + Polynomial.X * b ^ 2 := hco.mul_dvd da db
    have hpa : pa ≠ 0 := by
      rintro rfl
      exact hD (zero_dvd_iff.mp da)
    have hpb : pb ≠ 0 := by
      rintro rfl
      exact hD (zero_dvd_iff.mp db)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hD
    rw [Polynomial.natDegree_mul hpa hpb] at hle
    have e1 : (a ^ 2).natDegree ≤ 2 * a.natDegree := Polynomial.natDegree_pow_le
    have e2 : (Polynomial.X * b ^ 2).natDegree ≤ 1 + 2 * b.natDegree := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_pow_le (p := b) (n := 2)
      rw [Polynomial.natDegree_X]
      omega
    have e3' := Polynomial.natDegree_add_le (a ^ 2) (Polynomial.X * b ^ 2)
    rcases le_max_iff.mp e3' with h | h <;> omega
  have hb0 : b = 0 := by
    by_contra hb0
    have e : a ^ 2 = -(Polynomial.X * b ^ 2) := eq_neg_of_add_eq_zero_left hD
    have e' := congrArg Polynomial.natDegree e
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_mul (pow_ne_zero 2 hb0), Polynomial.natDegree_pow] at e'
    omega
  refine ⟨?_, hb0⟩
  rw [hb0] at hD
  simpa using hD

end F2tAux

open F2tAux in
theorem Conjectures.Goldbach.F2tCase2MultiU3Elimination : ((∀ (pa pb a b : Polynomial (ZMod 2)) (ts tu : ℕ), IsCoprime pa pb → a.natDegree < ts → b.natDegree < tu → 2 * ts < pa.natDegree + pb.natDegree → 2 * tu + 1 < pa.natDegree + pb.natDegree → pa ∣ (a ^ 2 + Polynomial.X * b ^ 2) → pb ∣ (a ^ 2 + Polynomial.X * b ^ 2) → a = 0 ∧ b = 0) ∧ (∀ (tu ts : ℕ) (K : AddSubgroup ((Fin tu → ZMod 2) × (Fin ts → ZMod 2))) (f : ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) → ℝ), letI : Fintype K := Fintype.ofFinite K; (|∑ x : (Fin tu → ZMod 2) × (Fin ts → ZMod 2), f x| / (Fintype.card ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) : ℝ)) ^ 8 ≤ (1 / ((Fintype.card ((Fin tu → ZMod 2) × (Fin ts → ZMod 2)) : ℝ) * (Fintype.card K : ℝ) ^ 3)) * ∑ k1 : K, ∑ k2 : K, ∑ k3 : K, ∑ x : (Fin tu → ZMod 2) × (Fin ts → ZMod 2), ∏ ε : Fin 3 → Bool, f (x + (if ε 0 then k1.1 else 0) + (if ε 1 then k2.1 else 0) + (if ε 2 then k3.1 else 0))) ∧ (∀ (R : Type) [CommRing R] [CharP R 2] (u x1 x2 x3 : R), ∑ ε : Fin 3 → Bool, (u + (if ε 0 then x1 else 0) + (if ε 1 then x2 else 0) + (if ε 2 then x3 else 0)) ^ 3 = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pa pb a b ts tu hco ha hb h1 h2 da db
    exact kernel pa pb a b ts tu hco ha hb h1 h2 da db
  · intro tu ts K f
    exact @u3 _ _ _ K (Fintype.ofFinite K) f
  · intro R _ _ u x1 x2 x3
    exact cubic R u x1 x2 x3
