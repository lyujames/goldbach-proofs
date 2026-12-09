import Mathlib

namespace MixedRadiusAux

open Metric Filter Topology

/-- Two-variable Cauchy estimate for the mixed derivative at the origin. -/
lemma core (f : ℂ → ℂ → ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (h1 : ∀ v : ℂ, ‖v‖ < ρ → DifferentiableOn ℂ (fun u : ℂ => f u v) (ball 0 ρ))
    (h2 : ∀ u : ℂ, ‖u‖ < ρ → DifferentiableOn ℂ (fun v : ℂ => f u v) (ball 0 ρ))
    (hb : ∀ u v : ℂ, ‖u‖ < ρ → ‖v‖ < ρ → ‖f u v‖ ≤ M) :
    ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ * ρ ^ 2 ≤ M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hb 0 0 (by simpa using hρ) (by simpa using hρ))
  by_cases hd : DifferentiableAt ℂ (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0
  swap
  · rw [deriv_zero_of_not_differentiableAt hd]; simpa using hM
  have h0 : ‖(0 : ℂ)‖ < ρ := by simpa using hρ
  have stepA : ∀ t : ℝ, 0 < t → t < ρ → ∀ v : ℂ, ‖v‖ < t →
      ‖deriv (fun u : ℂ => f u v) 0 - deriv (fun u : ℂ => f u 0) 0‖
        ≤ (M / (t - ‖v‖) * ‖v‖) / t := by
    intro t ht htρ v hv
    have hvρ : ‖v‖ < ρ := lt_trans hv htρ
    have d1 : DifferentiableAt ℂ (fun u : ℂ => f u v) 0 :=
      (h1 v hvρ).differentiableAt (isOpen_ball.mem_nhds (by simpa using hρ))
    have d2 : DifferentiableAt ℂ (fun u : ℂ => f u 0) 0 :=
      (h1 0 h0).differentiableAt (isOpen_ball.mem_nhds (by simpa using hρ))
    have e : deriv (fun u : ℂ => f u v) 0 - deriv (fun u : ℂ => f u 0) 0
        = deriv (fun u : ℂ => f u v - f u 0) 0 := (deriv_fun_sub d1 d2).symm
    rw [e]
    have hsub : closedBall (0 : ℂ) t ⊆ ball 0 ρ := closedBall_subset_ball htρ
    have hdc : DiffContOnCl ℂ (fun u : ℂ => f u v - f u 0) (ball 0 t) :=
      ((h1 v hvρ).fun_sub (h1 0 h0)).diffContOnCl_ball hsub
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht hdc ?_
    intro u hu
    have hut : ‖u‖ = t := by simpa using hu
    have huρ : ‖u‖ < ρ := by rw [hut]; exact htρ
    have hpos : 0 < t - ‖v‖ := by linarith
    have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (f := fun w : ℂ => f u w) (s := closedBall (0 : ℂ) ‖v‖) (C := M / (t - ‖v‖))
      (x := 0) (y := v) ?_ ?_ (convex_closedBall 0 ‖v‖) (by simp) (by simp)
    · simpa using key
    · intro x hx
      have hx' : ‖x‖ ≤ ‖v‖ := by simpa using hx
      exact (h2 u huρ).differentiableAt (isOpen_ball.mem_nhds (by simpa using lt_of_le_of_lt hx' hvρ))
    · intro x hx
      have hx' : ‖x‖ ≤ ‖v‖ := by simpa using hx
      have hs2 : closedBall x (t - ‖v‖) ⊆ ball (0 : ℂ) ρ := by
        intro y hy
        have hy' : ‖y - x‖ ≤ t - ‖v‖ := by simpa [dist_eq_norm] using hy
        have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
        have : ‖y‖ < ρ := by linarith
        simpa using this
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hpos
        ((h2 u huρ).diffContOnCl_ball hs2) ?_
      intro y hy
      have hyb : y ∈ ball (0 : ℂ) ρ := hs2 (sphere_subset_closedBall hy)
      exact hb u y huρ (by simpa using hyb)
  have stepB : ∀ t : ℝ, 0 < t → t < ρ →
      ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤ M / t / t := by
    intro t ht htρ
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).norm
    have hup : Tendsto (fun v : ℂ => M / (t - ‖v‖) / t) (𝓝[≠] (0 : ℂ)) (𝓝 (M / t / t)) := by
      have hc : ContinuousAt (fun v : ℂ => M / (t - ‖v‖) / t) 0 := by
        refine ContinuousAt.div_const (ContinuousAt.div continuousAt_const ?_ ?_) _
        · exact (continuous_const.sub continuous_norm).continuousAt
        · show t - ‖(0 : ℂ)‖ ≠ 0
          rw [norm_zero, sub_zero]; exact ht.ne'
      have := hc.tendsto
      simp only [norm_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hs hup ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) ht)] with v hv0 hvt
    have hv0' : v ≠ 0 := hv0
    have hvt' : ‖v‖ < t := by simpa using hvt
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0'
    have hA := stepA t ht htρ v hvt'
    rw [slope_def_module, sub_zero, norm_smul, norm_inv]
    calc ‖v‖⁻¹ * ‖deriv (fun u : ℂ => f u v) 0 - deriv (fun u : ℂ => f u 0) 0‖
        ≤ ‖v‖⁻¹ * ((M / (t - ‖v‖) * ‖v‖) / t) :=
          mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hvpos.le)
      _ = M / (t - ‖v‖) / t := by field_simp
  have stepC : ∀ t : ℝ, 0 < t → t < ρ →
      ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ * t ^ 2 ≤ M := by
    intro t ht htρ
    have := stepB t ht htρ
    rw [div_div, le_div_iff₀ (by positivity)] at this
    nlinarith [this]
  have htend : Tendsto
      (fun t : ℝ => ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ * t ^ 2)
      (𝓝[<] ρ) (𝓝 (‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ * ρ ^ 2)) := by
    have hc : Continuous
        (fun t : ℝ => ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ * t ^ 2) := by
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with t ht
  exact stepC t ht.1 ht.2

end MixedRadiusAux

open MixedRadiusAux in
theorem Conjectures.Goldbach.AlpogeRouteRatiosAdaptiveMixedRadius : (∀ (f : ℂ → ℂ → ℂ) (q η ω ε C : ℝ),
  3 ≤ q → 0 < η → 0 ≤ ω → ω ≤ 1/2 → 0 ≤ ε → 0 ≤ C →
  let r : ℝ := η/4
  (∀ v : ℂ, ‖v‖ < r →
    DifferentiableOn ℂ (fun u : ℂ => f u v) (Metric.ball 0 r)) →
  (∀ u : ℂ, ‖u‖ < r →
    DifferentiableOn ℂ (fun v : ℂ => f u v) (Metric.ball 0 r)) →
  (∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
    ∀ (u v : ℂ), ‖u‖ < ρ → ‖v‖ < ρ →
      ‖f u v‖ ≤ C*q^(1-ω+84*(η+ρ)+ε)) →
  ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤
    Real.exp 2 * C * q^(1-ω+84*η+ε) * max ((4/η)^2) ((42*Real.log q)^2)) := by
  intro f q η ω ε C hq hη _ _ _ hC r h1 h2 hb
  have hq0 : 0 < q := by linarith
  have hL : 0 < Real.log q := Real.log_pos (by linarith)
  have hr : 0 < r := by positivity
  obtain ⟨ρ, hρ, hρr, hρL, hmax⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ρ * (42 * Real.log q) ≤ 1 ∧
      1 / ρ ^ 2 ≤ max ((4/η)^2) ((42*Real.log q)^2) := by
    by_cases hc : r * (42 * Real.log q) ≤ 1
    · refine ⟨r, hr, le_rfl, hc, le_max_of_le_left (le_of_eq ?_)⟩
      show 1 / (η / 4) ^ 2 = (4 / η) ^ 2
      field_simp
    · have hc' : 1 < r * (42 * Real.log q) := not_le.mp hc
      have h42 : 0 < 42 * Real.log q := by positivity
      refine ⟨1 / (42 * Real.log q), by positivity, ?_, ?_, le_max_of_le_right (le_of_eq ?_)⟩
      · rw [div_le_iff₀ h42]; exact hc'.le
      · rw [one_div, inv_mul_cancel₀ h42.ne']
      · field_simp
  have hcore := core f ρ (C*q^(1-ω+84*(η+ρ)+ε)) hρ
    (fun v hv => (h1 v (lt_of_lt_of_le hv hρr)).mono (Metric.ball_subset_ball hρr))
    (fun u hu => (h2 u (lt_of_lt_of_le hu hρr)).mono (Metric.ball_subset_ball hρr))
    (fun u v hu hv => hb ρ hρ hρr u v hu hv)
  have hsplit : q^(1-ω+84*(η+ρ)+ε) = q^(1-ω+84*η+ε) * q^(84*ρ) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hexp : q^(84*ρ) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hq0]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hqa : 0 < q^(1-ω+84*η+ε) := Real.rpow_pos_of_pos hq0 _
  have hqb : 0 < q^(84*ρ) := Real.rpow_pos_of_pos hq0 _
  have hD : ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖
      ≤ C*q^(1-ω+84*(η+ρ)+ε) * (1 / ρ ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact hcore
  refine hD.trans ?_
  rw [hsplit]
  calc C * (q^(1-ω+84*η+ε) * q^(84*ρ)) * (1 / ρ ^ 2)
      = (C * q^(1-ω+84*η+ε)) * q^(84*ρ) * (1 / ρ ^ 2) := by ring
    _ ≤ (C * q^(1-ω+84*η+ε)) * Real.exp 2 * max ((4/η)^2) ((42*Real.log q)^2) := by
        gcongr
    _ = Real.exp 2 * C * q^(1-ω+84*η+ε) * max ((4/η)^2) ((42*Real.log q)^2) := by ring
