import Mathlib

/-!
Lemma 14.9 (major/minor arc square estimate), pointwise form.

Proof outline.  Write `F`, `G` for the two (finite) exponential sums.  By orthogonality the
correlation sum equals the integral of `F G e(-N.)` over `[0,1)`, so the quantity to bound is the
integral over `[0,1) \ M0`.  Cauchy-Schwarz bounds its square by
`(∫_{[0,1) \ M0} |F|^2) (∫_0^1 |G|^2)`, the second factor being `∑ |g|^2` by Parseval.
The first factor `A` satisfies both `A ≤ ∑ |f|^2` (Parseval) and `A ≤ ⌈H0⌉ * Ups^2`
(cover `[0,1)` by `⌈H0⌉` windows of length `1/H0`), whence `A ≤ 2 H0 Ups ‖f‖_2`.
-/

namespace KcOmegaMajorMinorIneqAux

open MeasureTheory

noncomputable def ee (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))

theorem ee_cont (k : ℤ) : Continuous (ee k) := by
  unfold ee; fun_prop

theorem ee_add (j k : ℤ) (θ : ℝ) : ee j θ * ee k θ = ee (j + k) θ := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ee_norm (k : ℤ) (θ : ℝ) : ‖ee k θ‖ = 1 := by
  unfold ee
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ)
      = ((2 * Real.pi * k * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem ee_conj (k : ℤ) (θ : ℝ) : (starRingEnd ℂ) (ee k θ) = ee (-k) θ := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast
  ring

theorem ee_integral (k : ℤ) :
    ∫ θ in Set.Ico (0:ℝ) 1, ee k θ = if k = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · subst h; simp [ee]
  · have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast h)
    unfold ee
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1:ℝ):ℂ)) = 1 := by
      have h2 := Complex.exp_int_mul_two_pi_mul_I k
      rw [← h2]; congr 1; push_cast; ring
    rw [h1]; simp

theorem dbl_integral (s t : Finset ℤ) (c : ℤ → ℤ → ℂ) (φ : ℤ → ℤ → ℤ) :
    ∫ θ in Set.Ico (0:ℝ) 1, ∑ n ∈ s, ∑ k ∈ t, c n k * ee (φ n k) θ
      = ∑ n ∈ s, ∑ k ∈ t, c n k * (if φ n k = 0 then 1 else 0) := by
  have hi : ∀ n k, IntegrableOn (fun θ => c n k * ee (φ n k) θ) (Set.Ico (0:ℝ) 1) :=
    fun n k => ((continuous_const.mul (ee_cont _)).integrableOn_Icc).mono_set
      Set.Ico_subset_Icc_self
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun k _ => hi n k))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun k _ => hi n k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MeasureTheory.integral_const_mul, ee_integral]

noncomputable def T (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ := ∑ n ∈ s, a n * ee n θ

theorem T_cont (s : Finset ℤ) (a : ℤ → ℂ) : Continuous (T s a) := by
  unfold T
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (ee_cont n))

theorem T_norm_le (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ‖T s a θ‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  unfold T
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, ee_norm, mul_one]

theorem conv_id (sf sg : Finset ℤ) (f g : ℤ → ℂ) (N : ℤ) (hg : ∀ n, n ∉ sg → g n = 0) :
    ∫ θ in Set.Ico (0:ℝ) 1, T sf f θ * T sg g θ * ee (-N) θ = ∑ m ∈ sf, f m * g (N - m) := by
  have h1 : ∀ θ, T sf f θ * T sg g θ * ee (-N) θ
      = ∑ n ∈ sf, ∑ k ∈ sg, (f n * g k) * ee (n + k - N) θ := by
    intro θ
    unfold T
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : n + k - N = n + k + -N := by ring
    rw [h2, ← ee_add, ← ee_add]
    ring
  simp_rw [h1]
  rw [dbl_integral]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : N - n ∈ sg
  · rw [Finset.sum_eq_single (N - n)]
    · rw [ite_eq_left (by ring), mul_one]
    · intro k _ hk
      rw [ite_eq_right, mul_zero]
      intro h3
      apply hk
      linarith
    · intro h3
      exact absurd h h3
  · rw [hg _ h, mul_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right, mul_zero]
    intro h3
    apply h
    have h4 : N - n = k := by linarith
    rw [h4]
    exact hk

theorem parseval (s : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ in Set.Ico (0:ℝ) 1, ‖T s a θ‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have h1 : ∀ θ, ((‖T s a θ‖ ^ 2 : ℝ) : ℂ)
      = ∑ n ∈ s, ∑ k ∈ s, (a n * (starRingEnd ℂ) (a k)) * ee (n - k) θ := by
    intro θ
    push_cast
    rw [← Complex.mul_conj']
    unfold T
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ee_conj, sub_eq_add_neg, ← ee_add]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [h1]
  rw [dbl_integral]
  push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_eq_single n]
  · rw [ite_eq_left (sub_self n), mul_one, Complex.mul_conj']
  · intro k _ hk
    rw [ite_eq_right, mul_zero]
    intro h3
    apply hk
    linarith
  · intro h3
    exact absurd hn h3

theorem cs_set (E : Set ℝ) (hE : E ⊆ Set.Icc (0:ℝ) 1) (u v : ℝ → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    (∫ θ in E, u θ * v θ) ^ 2 ≤ (∫ θ in E, u θ ^ 2) * (∫ θ in E, v θ ^ 2) := by
  have io : ∀ w : ℝ → ℝ, Continuous w → IntegrableOn w E :=
    fun w hw => (hw.integrableOn_Icc).mono_set hE
  have key : ∀ x : ℝ, 0 ≤ (∫ θ in E, u θ ^ 2) * (x * x) + (-2 * ∫ θ in E, u θ * v θ) * x
      + ∫ θ in E, v θ ^ 2 := by
    intro x
    have h1 : IntegrableOn (fun θ => x * x * u θ ^ 2) E := io _ (by fun_prop)
    have h2 : IntegrableOn (fun θ => (-2 * x) * (u θ * v θ)) E := io _ (by fun_prop)
    have h3 : IntegrableOn (fun θ => v θ ^ 2) E := io _ (by fun_prop)
    have e : ∀ θ, (x * u θ - v θ) ^ 2
        = x * x * u θ ^ 2 + (-2 * x) * (u θ * v θ) + v θ ^ 2 := by
      intro θ; ring
    have h4 : ∫ θ in E, (x * u θ - v θ) ^ 2
        = (∫ θ in E, u θ ^ 2) * (x * x) + (-2 * ∫ θ in E, u θ * v θ) * x
          + ∫ θ in E, v θ ^ 2 := by
      simp_rw [e]
      have h12 : IntegrableOn (fun θ => x * x * u θ ^ 2 + (-2 * x) * (u θ * v θ)) E :=
        io _ (by fun_prop)
      rw [integral_add h12 h3, integral_add h1 h2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    rw [← h4]
    exact integral_nonneg (fun θ => sq_nonneg _)
  have h5 := discrim_le_zero key
  unfold discrim at h5
  nlinarith

theorem core (sf sg : Finset ℤ) (f g : ℤ → ℂ) (hg : ∀ n, n ∉ sg → g n = 0)
    (M0 : Set ℝ) (hM : MeasurableSet M0) (H0 : ℝ) (hH : 1 ≤ H0) (N : ℤ) :
    ‖(∑ m ∈ sf, f m * g (N - m))
        - ∫ θ in M0 ∩ Set.Ico 0 1, T sf f θ * T sg g θ * ee (-N) θ‖ ^ 2
      ≤ 2 * H0 * Real.sqrt (sSup {v : ℝ | ∃ ϑ0 : ℝ,
            v = ∫ θ in M0ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), ‖T sf f θ‖ ^ 2})
        * Real.sqrt (∑ n ∈ sf, ‖f n‖ ^ 2) * (∑ n ∈ sg, ‖g n‖ ^ 2) := by
  have hH0 : (0:ℝ) < H0 := by linarith
  set S : Set ℝ := {v : ℝ | ∃ ϑ0 : ℝ,
    v = ∫ θ in M0ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), ‖T sf f θ‖ ^ 2} with hS
  set h : ℝ → ℝ := fun θ => ‖T sf f θ‖ ^ 2 with hh
  have hhc : Continuous h := by
    rw [hh]; exact ((T_cont sf f).norm).pow 2
  have hh0 : ∀ θ, 0 ≤ h θ := fun θ => sq_nonneg _
  have hgc : Continuous (fun θ => ‖T sg g θ‖ ^ 2) := ((T_cont sg g).norm).pow 2
  set E : Set ℝ := Set.Ico (0:ℝ) 1 \ M0 with hEdef
  have hEsub : E ⊆ Set.Icc (0:ℝ) 1 := fun x hx => Set.Ico_subset_Icc_self hx.1
  have hEmeas : MeasurableSet E := measurableSet_Ico.diff hM
  have hPc : Continuous (fun θ => T sf f θ * T sg g θ * ee (-N) θ) :=
    ((T_cont sf f).mul (T_cont sg g)).mul (ee_cont _)
  have hPint : IntegrableOn (fun θ => T sf f θ * T sg g θ * ee (-N) θ) (Set.Ico (0:ℝ) 1) :=
    (hPc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  -- the difference is the integral over the minor arcs
  have hD : (∑ m ∈ sf, f m * g (N - m))
      - ∫ θ in M0 ∩ Set.Ico 0 1, T sf f θ * T sg g θ * ee (-N) θ
      = ∫ θ in E, T sf f θ * T sg g θ * ee (-N) θ := by
    rw [← conv_id sf sg f g N hg, Set.inter_comm, ← integral_inter_add_sdiff hM hPint]
    ring
  rw [hD]
  set I : ℝ := ∫ θ in E, ‖T sf f θ‖ * ‖T sg g θ‖ with hI
  have hnI : ‖∫ θ in E, T sf f θ * T sg g θ * ee (-N) θ‖ ≤ I := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [norm_mul, ee_norm, mul_one]
  have hI0 : 0 ≤ I := integral_nonneg (fun θ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set A : ℝ := ∫ θ in E, h θ with hA
  set B : ℝ := ∫ θ in E, ‖T sg g θ‖ ^ 2 with hB
  have hcs : I ^ 2 ≤ A * B :=
    cs_set E hEsub (fun θ => ‖T sf f θ‖) (fun θ => ‖T sg g θ‖) (T_cont sf f).norm
      (T_cont sg g).norm
  have hA0 : 0 ≤ A := integral_nonneg hh0
  have hEle : E ≤ᵐ[volume] Set.Ico (0:ℝ) 1 := Filter.Eventually.of_forall (fun x hx => Set.sdiff_subset hx)
  have hBle : B ≤ ∑ n ∈ sg, ‖g n‖ ^ 2 := by
    rw [← parseval sg g]
    exact setIntegral_mono_set ((hgc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self)
      (Filter.Eventually.of_forall fun θ => sq_nonneg _) hEle
  have hAle : A ≤ ∑ n ∈ sf, ‖f n‖ ^ 2 := by
    rw [← parseval sf f]
    exact setIntegral_mono_set ((hhc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self)
      (Filter.Eventually.of_forall hh0) hEle
  -- the supremum
  have hbdd : BddAbove S := by
    refine ⟨(∑ n ∈ sf, ‖f n‖) ^ 2 * (1 / H0), ?_⟩
    rintro v ⟨ϑ0, rfl⟩
    have hle : ϑ0 - 1 / (2 * H0) ≤ ϑ0 + 1 / (2 * H0) := by
      have : 0 < 1 / (2 * H0) := by positivity
      linarith
    have h1 : ∫ θ in M0ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), h θ
        ≤ ∫ θ in Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), h θ :=
      setIntegral_mono_set hhc.integrableOn_Icc (Filter.Eventually.of_forall hh0)
        (Filter.Eventually.of_forall (fun x hx => Set.inter_subset_right hx))
    have h2 : ‖∫ θ in Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), h θ‖
        ≤ (∑ n ∈ sf, ‖f n‖) ^ 2 * volume.real (Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0))) := by
      refine norm_setIntegral_le_of_norm_le_const (by simp) ?_
      intro θ _
      rw [Real.norm_of_nonneg (hh0 θ)]
      exact pow_le_pow_left₀ (norm_nonneg _) (T_norm_le sf f θ) 2
    rw [Real.volume_real_Icc_of_le hle] at h2
    have h3 : ϑ0 + 1 / (2 * H0) - (ϑ0 - 1 / (2 * H0)) = 1 / H0 := by
      field_simp; ring
    rw [h3] at h2
    exact h1.trans ((le_abs_self _).trans h2)
  have hs0 : 0 ≤ sSup S := by
    apply Real.sSup_nonneg
    rintro v ⟨ϑ0, rfl⟩
    exact integral_nonneg hh0
  -- covering by windows
  set K : ℕ := ⌈H0⌉₊ with hK
  have hKle : (K : ℝ) ≤ 2 * H0 := by
    have := Nat.ceil_lt_add_one hH0.le
    linarith
  set W : ℕ → Set ℝ := fun i => M0ᶜ ∩ Set.Icc (((2 * (i:ℝ) + 1) / (2 * H0)) - 1 / (2 * H0))
    (((2 * (i:ℝ) + 1) / (2 * H0)) + 1 / (2 * H0)) with hW
  have hWmeas : ∀ i, MeasurableSet (W i) := fun i => hM.compl.inter measurableSet_Icc
  have hWint : ∀ i, IntegrableOn h (W i) :=
    fun i => (hhc.integrableOn_Icc).mono_set Set.inter_subset_right
  have hWs : ∀ i, ∫ θ in W i, h θ ≤ sSup S := fun i => le_csSup hbdd ⟨_, rfl⟩
  have hpt : ∀ θ, E.indicator h θ ≤ ∑ i ∈ Finset.range K, (W i).indicator h θ := by
    intro θ
    by_cases hθ : θ ∈ E
    · obtain ⟨⟨h0, h1⟩, hM'⟩ := hθ
      have hθE : θ ∈ E := ⟨⟨h0, h1⟩, hM'⟩
      have hnn : 0 ≤ θ * H0 := mul_nonneg h0 hH0.le
      have hi : ⌊θ * H0⌋₊ < K := by
        rw [Nat.floor_lt hnn]
        have h2 : θ * H0 < H0 := by nlinarith
        exact lt_of_lt_of_le h2 (Nat.le_ceil H0)
      have hfl : ((⌊θ * H0⌋₊ : ℕ) : ℝ) ≤ θ * H0 := Nat.floor_le hnn
      have hfu : θ * H0 < ((⌊θ * H0⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmem : θ ∈ W ⌊θ * H0⌋₊ := by
        refine ⟨hM', ?_, ?_⟩
        · rw [← sub_div, div_le_iff₀ (by positivity)]
          nlinarith
        · rw [← add_div, le_div_iff₀ (by positivity)]
          nlinarith
      rw [Set.indicator_of_mem hθE]
      calc h θ = (W ⌊θ * H0⌋₊).indicator h θ := (Set.indicator_of_mem hmem h).symm
        _ ≤ ∑ i ∈ Finset.range K, (W i).indicator h θ :=
          Finset.single_le_sum (f := fun j => (W j).indicator h θ)
            (fun j _ => Set.indicator_nonneg (fun x _ => hh0 x) θ) (Finset.mem_range.2 hi)
    · rw [Set.indicator_of_notMem hθ]
      exact Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun x _ => hh0 x) θ)
  have hAK : A ≤ K * sSup S := by
    have hEint : IntegrableOn h E := (hhc.integrableOn_Icc).mono_set hEsub
    calc A = ∫ θ, E.indicator h θ := (integral_indicator hEmeas).symm
      _ ≤ ∫ θ, ∑ i ∈ Finset.range K, (W i).indicator h θ :=
          integral_mono ((integrable_indicator_iff hEmeas).2 hEint)
            (integrable_finsetSum _ (fun i _ => (integrable_indicator_iff (hWmeas i)).2 (hWint i)))
            hpt
      _ = ∑ i ∈ Finset.range K, ∫ θ, (W i).indicator h θ :=
          integral_finsetSum _ (fun i _ => (integrable_indicator_iff (hWmeas i)).2 (hWint i))
      _ = ∑ i ∈ Finset.range K, ∫ θ in W i, h θ :=
          Finset.sum_congr rfl (fun i _ => integral_indicator (hWmeas i))
      _ ≤ ∑ i ∈ Finset.range K, sSup S := Finset.sum_le_sum (fun i _ => hWs i)
      _ = K * sSup S := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- final arithmetic
  set nf2 : ℝ := ∑ n ∈ sf, ‖f n‖ ^ 2 with hnf2
  set ng2 : ℝ := ∑ n ∈ sg, ‖g n‖ ^ 2 with hng2
  have hnf0 : 0 ≤ nf2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hB0 : 0 ≤ B := integral_nonneg (fun θ => sq_nonneg _)
  have hss : Real.sqrt (sSup S) ^ 2 = sSup S := Real.sq_sqrt hs0
  have hsn : Real.sqrt nf2 ^ 2 = nf2 := Real.sq_sqrt hnf0
  have hrhs0 : 0 ≤ 2 * H0 * Real.sqrt (sSup S) * Real.sqrt nf2 := by positivity
  have hA2 : A ≤ 2 * H0 * Real.sqrt (sSup S) * Real.sqrt nf2 := by
    have h1 : A ^ 2 ≤ (2 * H0 * Real.sqrt (sSup S) * Real.sqrt nf2) ^ 2 := by
      have h2 : A ^ 2 ≤ nf2 * (2 * H0 * sSup S) := by
        have h3 : A ≤ 2 * H0 * sSup S :=
          hAK.trans (mul_le_mul_of_nonneg_right hKle hs0)
        calc A ^ 2 = A * A := sq A
          _ ≤ nf2 * (2 * H0 * sSup S) := mul_le_mul hAle h3 hA0 hnf0
      have h4 : (2 * H0 * Real.sqrt (sSup S) * Real.sqrt nf2) ^ 2
          = (2 * H0) * (nf2 * (2 * H0 * sSup S)) := by
        rw [mul_pow, mul_pow, hss, hsn]; ring
      rw [h4]
      have h5 : 0 ≤ nf2 * (2 * H0 * sSup S) := by positivity
      nlinarith
    exact (abs_le_of_sq_le_sq' h1 hrhs0).2
  calc ‖∫ θ in E, T sf f θ * T sg g θ * ee (-N) θ‖ ^ 2 ≤ I ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnI 2
    _ ≤ A * B := hcs
    _ ≤ (2 * H0 * Real.sqrt (sSup S) * Real.sqrt nf2) * ng2 :=
        mul_le_mul hA2 hBle hB0 hrhs0

end KcOmegaMajorMinorIneqAux

open KcOmegaMajorMinorIneqAux in
theorem Conjectures.Goldbach.KcOmegaMajorMinorIneq : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (f0 g0 : ℤ → ℂ) (M0 : Set ℝ) (H0 : ℝ) (N0 : ℤ), (Function.support f0).Finite → (Function.support g0).Finite → MeasurableSet M0 → (∀ x : ℝ, ∀ n : ℤ, x ∈ M0 ↔ x + (n:ℝ) ∈ M0) → 1 ≤ H0 →
      let Sf : ℝ → ℂ := fun ϑ => ∑' n : ℤ, f0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
      let Sg : ℝ → ℂ := fun ϑ => ∑' n : ℤ, g0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
      let Ups : ℝ := Real.sqrt (sSup {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2)})
      ∀ N : ℤ, |(N:ℝ) - (N0:ℝ)| ≤ H0 →
        ‖(∑' m : ℤ, f0 m * g0 (N - m)) - MeasureTheory.integral (MeasureTheory.volume.restrict (M0 ∩ Set.Ico 0 1)) (fun ϑ : ℝ => Sf ϑ * Sg ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ)))‖^2 ≤ C * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖^2) * (∑' n : ℤ, ‖g0 n‖^2)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro f0 g0 M0 H0 N0 hf hg hM _ hH
  have hSf : (fun ϑ : ℝ => ∑' n : ℤ, f0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ)))
      = T hf.toFinset f0 := by
    funext ϑ
    unfold T ee
    refine tsum_eq_sum (fun n hn => ?_)
    have h0 : f0 n = 0 := by
      by_contra h1
      exact hn (hf.mem_toFinset.2 h1)
    rw [h0, zero_mul]
  have hSg : (fun ϑ : ℝ => ∑' n : ℤ, g0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ)))
      = T hg.toFinset g0 := by
    funext ϑ
    unfold T ee
    refine tsum_eq_sum (fun n hn => ?_)
    have h0 : g0 n = 0 := by
      by_contra h1
      exact hn (hg.mem_toFinset.2 h1)
    rw [h0, zero_mul]
  have hg0 : ∀ n, n ∉ hg.toFinset → g0 n = 0 := by
    intro n hn
    by_contra h1
    exact hn (hg.mem_toFinset.2 h1)
  have hf0 : ∀ n, n ∉ hf.toFinset → f0 n = 0 := by
    intro n hn
    by_contra h1
    exact hn (hf.mem_toFinset.2 h1)
  intro Sf Sg Ups N _
  have e1 : (∑' m : ℤ, f0 m * g0 (N - m)) = ∑ m ∈ hf.toFinset, f0 m * g0 (N - m) :=
    tsum_eq_sum (fun n hn => by rw [hf0 n hn, zero_mul])
  have e2 : (∑' n : ℤ, ‖f0 n‖ ^ 2) = ∑ n ∈ hf.toFinset, ‖f0 n‖ ^ 2 :=
    tsum_eq_sum (fun n hn => by rw [hf0 n hn]; simp)
  have e3 : (∑' n : ℤ, ‖g0 n‖ ^ 2) = ∑ n ∈ hg.toFinset, ‖g0 n‖ ^ 2 :=
    tsum_eq_sum (fun n hn => by rw [hg0 n hn]; simp)
  have e4 : ∀ ϑ : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ)) = ee (-N) ϑ := by
    intro ϑ
    unfold ee
    congr 1
    push_cast
    ring
  have hSf' : Sf = T hf.toFinset f0 := hSf
  have hSg' : Sg = T hg.toFinset g0 := hSg
  have hU : Ups = Real.sqrt (sSup {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖T hf.toFinset f0 ϑ‖^2)}) := by
    rw [← hSf']
  rw [hU, hSf', hSg', e1, e2, e3]
  simp_rw [e4]
  exact core hf.toFinset hg.toFinset f0 g0 hg0 M0 hM H0 hH N
