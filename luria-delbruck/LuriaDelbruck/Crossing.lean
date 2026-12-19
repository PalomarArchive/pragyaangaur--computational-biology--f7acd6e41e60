module

public import LuriaDelbruck.Statement

@[expose] public section

open Real Set Filter
namespace LuriaDelbruck

noncomputable def logStep (x : ℝ) := log (x + 1) - log x
noncomputable def crossing (x g : ℝ) :=
  2*x+1 - x*exp (logStep x * g) - (x+1)*exp (-logStep (x+1) * g)

lemma logStep_pos {x : ℝ} (hx : 0 < x) : 0 < logStep x := by
  unfold logStep
  exact sub_pos.mpr (Real.strictMonoOn_log hx (show x+1 ∈ Ioi 0 from by exact add_pos hx zero_lt_one) (by linarith))

lemma weightedLogStep_strictMono : StrictMonoOn (fun x : ℝ => x * logStep x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · apply ContinuousOn.mul continuous_id.continuousOn
    exact (Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => by change x + 1 ≠ 0; linarith [mem_Ioi.mp hx])).sub
      (Real.continuousOn_log.mono fun x hx => ne_of_gt (mem_Ioi.mp hx))
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := hx
    have hx1 : 0 < x + 1 := by positivity
    have hd : HasDerivAt (fun y : ℝ => y * logStep y)
        (logStep x - 1/(x+1)) x := by
      have h := ((hasDerivAt_id x).mul
        (((Real.hasDerivAt_log hx1.ne').comp x ((hasDerivAt_id x).add_const 1)).sub
          (Real.hasDerivAt_log hx'.ne')))
      unfold logStep
      convert h using 1
      · ext y; rfl
      · simp [Function.comp_def]; field_simp; ring
    rw [hd.deriv]
    have h := Real.log_lt_sub_one_of_pos (div_pos hx' hx1) (by
      intro he
      have := (div_eq_iff hx1.ne').mp he
      linarith)
    rw [Real.log_div hx'.ne' hx1.ne'] at h
    unfold logStep
    have hid : x / (x+1) - 1 = -(1/(x+1)) := by field_simp; ring
    rw [hid] at h
    linarith

lemma crossing_diff {x : ℝ} (hx : 0 < x) (g : ℝ) :
    psi g (x+1) - psi g x = exp (log (x+1) * (-g)) * crossing x g := by
  have h1 : 0 < x+1 := by positivity
  have h2 : 0 < x+1+1 := by positivity
  unfold psi crossing logStep
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2]
  have e1 : exp (log (x+1) * (-g)) * exp ((log (x+1)-log x)*g) =
      exp (log x * (-g)) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : exp (log (x+1) * (-g)) * exp (-(log (x+1+1)-log (x+1))*g) =
      exp (log (x+1+1) * (-g)) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (2*x+1)*exp (log (x+1) * (-g)) - x*exp (log x * (-g)) -
        (x+1)*exp (log (x+1+1) * (-g)) := by ring
    _ = _ := by rw [← e1, ← e2]; ring

lemma crossing_zero (x : ℝ) : crossing x 0 = 0 := by simp [crossing]; ring

lemma psi_one {x : ℝ} (hx : 0 < x) : psi 1 x = 1/(x+1) := by
  unfold psi
  rw [Real.rpow_neg hx.le, Real.rpow_neg (by positivity : 0 ≤ x+1)]
  norm_num
  field_simp
  ring

lemma crossing_one_neg {x : ℝ} (hx : 0 < x) : crossing x 1 < 0 := by
  have h := crossing_diff hx 1
  rw [psi_one (by positivity : 0 < x+1), psi_one hx] at h
  have hp : 0 < exp (log (x+1) * (-1)) := Real.exp_pos _
  have hn : 1/(x+1+1) < 1/(x+1) := by gcongr; linarith
  by_contra! hnn
  have hm := mul_nonneg hp.le hnn
  linarith

noncomputable def crossingDeriv (x g : ℝ) :=
  -x * logStep x * exp (logStep x * g) +
  (x+1) * logStep (x+1) * exp (-logStep (x+1) * g)

lemma crossing_hasDeriv (x g : ℝ) : HasDerivAt (crossing x) (crossingDeriv x g) g := by
  have h1 := ((hasDerivAt_id g).const_mul (logStep x)).exp.const_mul x
  have h2 := ((hasDerivAt_id g).const_mul (-logStep (x+1))).exp.const_mul (x+1)
  have h := ((hasDerivAt_const g (2*x+1)).sub h1).sub h2
  convert h using 1
  · ext y; rfl
  · simp [crossingDeriv]; ring

lemma crossing_strictConcave {x : ℝ} (hx : 0 < x) : StrictConcaveOn ℝ univ (crossing x) := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · unfold crossing; fun_prop
  · intro a b hab
    rw [(crossing_hasDeriv x a).deriv, (crossing_hasDeriv x b).deriv]
    have h1 := logStep_pos hx
    have h2 := logStep_pos (show 0 < x+1 by positivity)
    have e1 : exp (logStep x * a) < exp (logStep x * b) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab h1)
    have e2 : exp (-logStep (x+1) * b) < exp (-logStep (x+1) * a) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos h2))
    unfold crossingDeriv
    have t1 := mul_lt_mul_of_neg_left e1 (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) h1)
    have t2 := mul_lt_mul_of_pos_left e2 (mul_pos (show 0 < x+1 by positivity) h2)
    linarith

lemma crossing_deriv_zero_pos {x : ℝ} (hx : 0 < x) : 0 < crossingDeriv x 0 := by
  have h := weightedLogStep_strictMono hx (show x+1 ∈ Ioi 0 by simp; positivity)
      (show x < x+1 by linarith)
  simp only [crossingDeriv, mul_zero, Real.exp_zero, mul_one]
  linarith

lemma crossing_pos_small {x : ℝ} (hx : 0 < x) : ∃ g ∈ Ioo (0:ℝ) 1, 0 < crossing x g := by
  have hc : Continuous (crossingDeriv x) := by unfold crossingDeriv; fun_prop
  have he : ∀ᶠ g in nhds (0:ℝ), 0 < crossingDeriv x g :=
    hc.continuousAt.eventually (lt_mem_nhds (crossing_deriv_zero_pos hx))
  obtain ⟨e, hepos, he⟩ := Metric.eventually_nhds_iff.mp he
  let g : ℝ := min (e/2) (1/2)
  have hg : 0 < g := lt_min (by positivity) (by norm_num)
  have hg1 : g < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hgE : g < e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hm : StrictMonoOn (crossing x) (Icc 0 g) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 g)
    · exact (show Continuous (crossing x) by unfold crossing; fun_prop).continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      rw [(crossing_hasDeriv x y).deriv]
      apply he
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_trans hy.2 hgE
  refine ⟨g, ⟨hg, hg1⟩, ?_⟩
  have h := hm (left_mem_Icc.mpr hg.le) (right_mem_Icc.mpr hg.le) hg
  rwa [crossing_zero] at h

lemma crossing_root {x : ℝ} (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ crossing x r = 0 := by
  obtain ⟨g, hg, hpos⟩ := crossing_pos_small hx
  have hc : Continuous (crossing x) := by unfold crossing; fun_prop
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hg.2.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (crossing x 1) (crossing x g) from
        ⟨(crossing_one_neg hx).le, hpos.le⟩)
  refine ⟨r, lt_of_lt_of_le hg.1 hr.1, lt_of_le_of_ne hr.2 ?_, hz⟩
  intro he
  rw [he] at hz
  exact (ne_of_lt (crossing_one_neg hx)) hz

lemma crossing_sign {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hz : crossing x r = 0) :
    (∀ g : ℝ, 0 < g → g < r → 0 < crossing x g) ∧
    (∀ g : ℝ, r < g → crossing x g < 0) := by
  have hc := crossing_strictConcave hx
  constructor
  · intro g hg hgr
    have hb : 0 < g/r := div_pos hg hr
    have ha : 0 < 1-g/r := by rw [sub_pos, div_lt_one hr]; exact hgr
    have h := hc.lt_on_open_segment' (mem_univ (0:ℝ)) (mem_univ r) (ne_of_lt hr)
        ha hb (by ring)
    rw [crossing_zero, hz, min_self] at h
    simp only [smul_eq_mul, mul_zero, zero_add] at h
    rwa [div_mul_cancel₀ _ hr.ne'] at h
  · intro g hrg
    have hg : 0 < g := lt_trans hr hrg
    have hb : 0 < r/g := div_pos hr hg
    have ha : 0 < 1-r/g := by rw [sub_pos, div_lt_one hg]; exact hrg
    have h := hc.lt_on_open_segment' (mem_univ (0:ℝ)) (mem_univ g) (ne_of_lt hg)
        ha hb (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at h
    rw [div_mul_cancel₀ _ hg.ne', crossing_zero, hz] at h
    exact (min_lt_iff.mp h).resolve_left (lt_irrefl _)

end LuriaDelbruck
