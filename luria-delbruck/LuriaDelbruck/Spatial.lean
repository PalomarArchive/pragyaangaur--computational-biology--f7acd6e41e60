module

public import LuriaDelbruck.Statement

@[expose] public section

open Real Set
namespace LuriaDelbruck

noncomputable def shape (g t : ℝ) := 1-g-t^g+g*t^(g+1)

lemma shape_hasDeriv (g : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (shape g) (g*t^(g-1)*((g+1)*t-1)) t := by
  have h1 := Real.hasDerivAt_rpow_const (x := t) (p := g) (Or.inl ht.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := t) (p := g+1) (Or.inl ht.ne')
  have h := ((hasDerivAt_const t (1-g)).sub h1).add (h2.const_mul g)
  convert h using 1
  · ext y; rfl
  · rw [show g+1-1 = g by ring, show g = g-1+1 by ring, Real.rpow_add ht, Real.rpow_one]
    ring

lemma shape_continuousOn (g : ℝ) : ContinuousOn (shape g) (Ioi 0) := by
  intro t ht
  exact (shape_hasDeriv g ht).continuousAt.continuousWithinAt

lemma shape_one (g : ℝ) : shape g 1 = 0 := by simp [shape]

lemma shape_neg_above {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (ht1 : t < 1)
    (h : 1/(g+1) ≤ t) : shape g t < 0 := by
  have hm : StrictMonoOn (shape g) (Icc t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t 1)
    · exact (shape_continuousOn g).mono fun y hy => lt_of_lt_of_le ht hy.1
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 := lt_trans ht hy.1
      rw [(shape_hasDeriv g hy0).deriv]
      have he : 1 < (g+1)*y := by
        have := (div_lt_iff₀ (show 0 < g+1 by positivity)).mp (lt_of_le_of_lt h hy.1)
        linarith
      exact mul_pos (mul_pos hg (Real.rpow_pos_of_pos hy0 _)) (sub_pos.mpr he)
  have hs := hm (left_mem_Icc.mpr ht1.le) (right_mem_Icc.mpr ht1.le) ht1
  rwa [shape_one] at hs

lemma shape_neg_after {g t u : ℝ} (hg : 0 < g) (ht : 0 < t) (htu : t < u)
    (hu1 : u < 1) (hs : shape g t ≤ 0) : shape g u < 0 := by
  by_cases h : 1/(g+1) ≤ u
  · exact shape_neg_above hg (lt_trans ht htu) hu1 h
  · have hm : StrictAntiOn (shape g) (Icc t u) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc t u)
      · exact (shape_continuousOn g).mono fun y hy => lt_of_lt_of_le ht hy.1
      · intro y hy
        rw [interior_Icc] at hy
        have hy0 := lt_trans ht hy.1
        rw [(shape_hasDeriv g hy0).deriv]
        have he : (g+1)*y < 1 := by
          have := (lt_div_iff₀ (show 0 < g+1 by positivity)).mp
            (lt_trans hy.2 (lt_of_not_ge h))
          linarith
        exact mul_neg_of_pos_of_neg (mul_pos hg (Real.rpow_pos_of_pos hy0 _)) (sub_neg.mpr he)
    exact lt_of_lt_of_le (hm (left_mem_Icc.mpr htu.le) (right_mem_Icc.mpr htu.le) htu) hs

noncomputable def ratio (x : ℝ) := x/(x+1)

lemma ratio_pos {x : ℝ} (hx : 0 < x) : 0 < ratio x := by unfold ratio; positivity
lemma ratio_lt_one {x : ℝ} (hx : 0 < x) : ratio x < 1 := by
  unfold ratio
  rw [div_lt_one (by positivity : 0 < x+1)]
  linarith
lemma ratio_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) : ratio x < ratio y := by
  have hy := lt_trans hx hxy
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity : 0 < x+1) (by positivity : 0 < y+1)]
  nlinarith

lemma psi_hasDeriv (g : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (psi g) (x^(-g)*shape g (ratio x)) x := by
  have hx1 : 0 < x+1 := by positivity
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -g) (Or.inl hx.ne')
  have h2 := (Real.hasDerivAt_rpow_const (x := x+1) (p := -g) (Or.inl hx1.ne')).comp x
    ((hasDerivAt_id x).add_const 1)
  have h := (hasDerivAt_id x).mul (h1.sub h2)
  convert h using 1
  · ext y; rfl
  · simp only [id_eq, mul_one, one_mul, Function.comp_def, Pi.sub_apply]
    unfold shape ratio
    rw [Real.rpow_add (div_pos hx hx1), Real.rpow_one, Real.div_rpow hx.le hx1.le]
    rw [Real.rpow_sub hx, Real.rpow_sub hx1, Real.rpow_one, Real.rpow_one]
    rw [Real.rpow_neg hx.le, Real.rpow_neg hx1.le]
    have hxp := (Real.rpow_pos_of_pos hx g).ne'
    have hx1p := (Real.rpow_pos_of_pos hx1 g).ne'
    field_simp
    ring

lemma psi_continuousOn (g : ℝ) : ContinuousOn (psi g) (Ioi 0) := by
  intro x hx
  exact (psi_hasDeriv g hx).continuousAt.continuousWithinAt

lemma psi_deriv_neg_after {g x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y)
    (h : deriv (psi g) x ≤ 0) : deriv (psi g) y < 0 := by
  have hy := lt_trans hx hxy
  rw [(psi_hasDeriv g hx).deriv] at h
  rw [(psi_hasDeriv g hy).deriv]
  have hs : shape g (ratio x) ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge h) (mul_pos (Real.rpow_pos_of_pos hx _) hp)
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy _)
    (shape_neg_after hg (ratio_pos hx) (ratio_strictMono hx hxy) (ratio_lt_one hy) hs)

lemma psi_deriv_neg_tail {g x : ℝ} (hg : 0 < g) (hx : 0 < x) (ht : 1/g < x) :
    deriv (psi g) x < 0 := by
  rw [(psi_hasDeriv g hx).deriv]
  apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx _)
  apply shape_neg_above hg (ratio_pos hx) (ratio_lt_one hx)
  unfold ratio
  rw [div_le_div_iff₀ (by positivity : 0 < g+1) (by positivity : 0 < x+1)]
  have := (div_lt_iff₀ hg).mp ht
  nlinarith

lemma psi_next_lt_after_eq {g x : ℝ} (hg : 0 < g) (hx : 0 < x)
    (he : psi g x = psi g (x+1)) : psi g (x+2) < psi g (x+1) := by
  obtain ⟨c, hc, hz⟩ := exists_deriv_eq_zero (show x < x+1 by linarith)
    ((psi_continuousOn g).mono fun y hy => lt_of_lt_of_le hx hy.1) he
  have hm : StrictAntiOn (psi g) (Icc (x+1) (x+2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (psi_continuousOn g).mono fun y hy => by
        change 0 < y
        have := hy.1
        linarith
    · intro y hy
      rw [interior_Icc] at hy
      exact psi_deriv_neg_after hg (lt_trans hx hc.1) (lt_trans hc.2 hy.1) hz.le
  exact hm (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)

lemma psi_next_lt_tail {g x : ℝ} (hg : 0 < g) (ht : 1/g < x) : psi g (x+1) < psi g x := by
  have hx : 0 < x := lt_trans (by positivity) ht
  have hm : StrictAntiOn (psi g) (Icc x (x+1)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (psi_continuousOn g).mono fun y hy => lt_of_lt_of_le hx hy.1
    · intro y hy
      rw [interior_Icc] at hy
      exact psi_deriv_neg_tail hg (lt_trans hx hy.1) (lt_trans ht hy.1)
  exact hm (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)

end LuriaDelbruck
