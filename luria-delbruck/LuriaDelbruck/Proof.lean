module

public import LuriaDelbruck.Crossing
public import LuriaDelbruck.Spatial

@[expose] public section

open Real Set Filter
namespace LuriaDelbruck

noncomputable def threshold (i : ℕ) : ℝ :=
  (crossing_root (show 0 < (i : ℝ)+1 by positivity)).choose

lemma threshold_spec (i : ℕ) :
    0 < threshold i ∧ threshold i < 1 ∧ crossing ((i : ℝ)+1) (threshold i) = 0 :=
  (crossing_root (show 0 < (i : ℝ)+1 by positivity)).choose_spec

lemma threshold_pos (i : ℕ) : 0 < threshold i := (threshold_spec i).1

lemma threshold_step_sign (i : ℕ) :
    (∀ g : ℝ, 0 < g → g < threshold i → psi g ((i : ℝ)+1) < psi g ((i : ℝ)+2)) ∧
    (∀ g : ℝ, threshold i < g → psi g ((i : ℝ)+2) < psi g ((i : ℝ)+1)) := by
  have hx : 0 < (i : ℝ)+1 := by positivity
  have hs := crossing_sign hx (threshold_pos i) (threshold_spec i).2.2
  constructor
  · intro g hg hgr
    have hd := crossing_diff hx g
    have hp := mul_pos (Real.exp_pos (log ((i : ℝ)+1+1)*(-g))) (hs.1 g hg hgr)
    rw [← hd] at hp
    have h := sub_pos.mp hp
    convert h using 2; ring
  · intro g hgr
    have hd := crossing_diff hx g
    have hn := mul_neg_of_pos_of_neg (Real.exp_pos (log ((i : ℝ)+1+1)*(-g))) (hs.2 g hgr)
    rw [← hd] at hn
    have h := sub_neg.mp hn
    convert h using 2; ring

lemma threshold_eq (i : ℕ) : psi (threshold i) ((i : ℝ)+1) = psi (threshold i) ((i : ℝ)+2) := by
  have hd := crossing_diff (show 0 < (i : ℝ)+1 by positivity) (threshold i)
  rw [(threshold_spec i).2.2, mul_zero] at hd
  have h := (sub_eq_zero.mp hd).symm
  convert h using 2; ring

lemma threshold_unique (i : ℕ) {g : ℝ} (hg : 0 < g) :
    psi g ((i : ℝ)+1) = psi g ((i : ℝ)+2) ↔ g = threshold i := by
  constructor
  · intro he
    rcases lt_trichotomy g (threshold i) with h | h | h
    · exact False.elim ((ne_of_lt ((threshold_step_sign i).1 g hg h)) he)
    · exact h
    · exact False.elim ((ne_of_gt ((threshold_step_sign i).2 g h)) he)
  · rintro rfl
    exact threshold_eq i

lemma threshold_lt_of_step_lt (i : ℕ) {g : ℝ} (hg : 0 < g)
    (h : psi g ((i : ℝ)+2) < psi g ((i : ℝ)+1)) : threshold i < g := by
  rcases lt_trichotomy g (threshold i) with hl | he | hh
  · exact False.elim ((not_lt_of_ge ((threshold_step_sign i).1 g hg hl).le) h)
  · subst g
    exact False.elim ((ne_of_gt h) (threshold_eq i))
  · exact hh

lemma threshold_succ_lt (i : ℕ) : threshold (i+1) < threshold i := by
  apply threshold_lt_of_step_lt (i+1) (threshold_pos i)
  have h := psi_next_lt_after_eq (threshold_pos i) (show 0 < (i : ℝ)+1 by positivity)
    (by convert threshold_eq i using 2; ring)
  push_cast
  convert h using 2

lemma threshold_strictAnti : StrictAnti threshold := strictAnti_nat_of_succ_lt threshold_succ_lt

lemma threshold_tendsto_zero : Tendsto threshold atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun i => lt_trans ha (threshold_pos i)
  · intro g hg
    obtain ⟨n, hn⟩ := exists_nat_gt (1/g : ℝ)
    have htail : psi g ((n : ℝ)+2) < psi g ((n : ℝ)+1) := by
      have h := psi_next_lt_tail hg (show 1/g < (n : ℝ)+1 by linarith)
      convert h using 2; ring
    have h := threshold_lt_of_step_lt n hg htail
    exact eventually_atTop.mpr ⟨n, fun i hi => lt_of_le_of_lt (threshold_strictAnti.antitone hi) h⟩

lemma step_pos {n : ℕ} (hn : 1 ≤ n) {g : ℝ} (hg : 0 < g) (h : g < threshold (n-1)) :
    psi g n < psi g (n+1) := by
  have he : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast (show n-1+1 = n by omega)
  have hs := (threshold_step_sign (n-1)).1 g hg h
  convert hs using 2 <;> linarith

lemma step_neg {n : ℕ} (hn : 1 ≤ n) {g : ℝ} (h : threshold (n-1) < g) :
    psi g (n+1) < psi g n := by
  have he : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast (show n-1+1 = n by omega)
  have hs := (threshold_step_sign (n-1)).2 g h
  convert hs using 2 <;> linarith

lemma threshold_mode (i : ℕ) (g : ℝ) (hl : threshold (i+1) < g) (hu : g < threshold i) :
    (∀ n : ℕ, 1 ≤ n → n < i+2 → psi g n < psi g (n+1)) ∧
    (∀ n : ℕ, i+2 ≤ n → psi g (n+1) < psi g n) := by
  constructor
  · intro n hn hn'
    exact step_pos hn (lt_trans (threshold_pos _) hl)
      (lt_of_lt_of_le hu (threshold_strictAnti.antitone (by omega)))
  · intro n hn
    exact step_neg (by omega) (lt_of_le_of_lt (threshold_strictAnti.antitone (by omega)) hl)

lemma above_first_threshold (g : ℝ) (hg : threshold 0 < g) (n : ℕ) (hn : 1 ≤ n) :
    psi g (n+1) < psi g n := by
  exact step_neg hn (lt_of_le_of_lt (threshold_strictAnti.antitone (Nat.zero_le _)) hg)

theorem conjecture : Conjecture := by
  refine ⟨threshold, ?_, threshold_strictAnti, threshold_tendsto_zero, threshold_mode,
    above_first_threshold⟩
  exact fun i => ⟨threshold_pos i, fun g hg => threshold_unique i hg⟩

#print axioms conjecture
end LuriaDelbruck
