module

public import LuriaDelbruck.Proof

@[expose] public section

open Set Real
namespace LuriaDelbruck

lemma unique_mode (i : ℕ) (g : ℝ) (hl : threshold (i+1) < g) (hu : g < threshold i)
    (n : ℕ) (hn : 1 ≤ n) (hne : n ≠ i+2) : psi g n < psi g (i+2 : ℕ) := by
  have h := threshold_mode i g hl hu
  have hinc : StrictMonoOn (fun k : ℕ => psi g k) (Icc 1 (i+2)) := by
    apply strictMonoOn_of_lt_succ ordConnected_Icc
    intro k _ hk hk'
    simpa only [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      h.1 k hk.1 (by have := hk'.2; simpa using this)
  have hdec : StrictAntiOn (fun k : ℕ => psi g k) (Ici (i+2)) := by
    apply strictAntiOn_of_succ_lt ordConnected_Ici
    intro k _ hk _
    simpa only [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using h.2 k hk
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact hinc ⟨hn, hh.le⟩ ⟨by omega, le_rfl⟩ hh
  · exact hdec (show i+2 ∈ Ici (i+2) from by simp) (show n ∈ Ici (i+2) from by exact hh.le) hh

lemma tie_mode (i n : ℕ) (hn : 1 ≤ n) (h1 : n ≠ i+1) (h2 : n ≠ i+2) :
    psi (threshold i) n < psi (threshold i) (i+1 : ℕ) := by
  have he : psi (threshold i) (i+1 : ℕ) = psi (threshold i) (i+2 : ℕ) := by
    push_cast
    exact threshold_eq i
  have hinc : StrictMonoOn (fun k : ℕ => psi (threshold i) k) (Icc 1 (i+1)) := by
    apply strictMonoOn_of_lt_succ ordConnected_Icc
    intro k _ hk hk'
    have hlt : k-1 < i := by
      have hlow := hk.1
      have := hk'.2
      change k+1 ≤ i+1 at this
      omega
    simpa only [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      step_pos hk.1 (threshold_pos i) (threshold_strictAnti hlt)
  have hdec : StrictAntiOn (fun k : ℕ => psi (threshold i) k) (Ici (i+2)) := by
    apply strictAntiOn_of_succ_lt ordConnected_Ici
    intro k _ hk _
    have hlt : i < k-1 := by
      change i+2 ≤ k at hk
      omega
    have hk1 : 1 ≤ k := by change i+2 ≤ k at hk; omega
    simpa only [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      step_neg hk1 (threshold_strictAnti hlt)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact hinc ⟨hn, h.le⟩ ⟨by omega, le_rfl⟩ h
  · rw [he]
    have hh : i+2 < n := by omega
    exact hdec (show i+2 ∈ Ici (i+2) from by simp) (show n ∈ Ici (i+2) from by exact hh.le) hh

lemma at_or_above_first_threshold (g : ℝ) (hg : threshold 0 ≤ g) (n : ℕ) (hn : 1 ≤ n) :
    psi g (n+1) ≤ psi g n := by
  rcases lt_or_eq_of_le hg with h | h
  · exact (above_first_threshold g h n hn).le
  · subst g
    by_cases he : n = 1
    · subst n
      have hh := threshold_eq 0
      norm_num at hh ⊢
      exact hh.ge
    · have hlt : 0 < n-1 := by omega
      exact (step_neg hn (threshold_strictAnti hlt)).le

/-- The terminal canonical coefficient before multiplication by theta. -/
noncomputable def terminal (g k delta : ℝ) : ℝ :=
  k * (k^(-g) - (k+delta)^(-g))

lemma terminal_nonneg {g k delta : ℝ} (hg : 0 < g) (hk : 0 < k) (hd : 0 ≤ delta) :
    0 ≤ terminal g k delta := by
  unfold terminal
  exact mul_nonneg hk.le (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hk (by linarith) (by linarith)))

lemma terminal_le_psi {g k delta : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hd : 0 ≤ delta) (hd1 : delta ≤ 1) : terminal g k delta ≤ psi g k := by
  unfold terminal psi
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < k+delta by linarith)
    (show k+delta ≤ k+1 by linarith) (show -g ≤ 0 by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hk.le

/-- The finite canonical sequence in the proof of Pakes's Theorem 1, extended by zeros. -/
noncomputable def canonical (theta g delta : ℝ) (K j : ℕ) : ℝ :=
  if j+1 < K then theta * psi g (j+1 : ℕ)
  else if j+1 = K then theta * terminal g K delta
  else 0

lemma canonical_antitone (theta g delta : ℝ) (K : ℕ)
    (ht : 0 ≤ theta) (hg : threshold 0 ≤ g) (hd : 0 ≤ delta) (hd1 : delta ≤ 1) (hK : 2 ≤ K) :
    Antitone (canonical theta g delta K) := by
  have hg0 := lt_of_lt_of_le (threshold_pos 0) hg
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  apply antitone_nat_of_succ_le
  intro j
  by_cases hlt : j+1+1 < K
  · have hlt' : j+1 < K := by omega
    simp only [canonical, hlt, hlt', ite_true]
    apply mul_le_mul_of_nonneg_left _ ht
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using
      (at_or_above_first_threshold g hg (j+1) (by omega))
  · by_cases he : j+1+1 = K
    · have hlt' : j+1 < K := by omega
      simp [canonical, he, hlt']
      apply mul_le_mul_of_nonneg_left _ ht
      apply le_trans (terminal_le_psi hg0 hk hd hd1)
      rw [← he]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one] using
        (at_or_above_first_threshold g hg (j+1) (by omega))
    · have hlt' : ¬ j+1 < K := by omega
      by_cases hj : j+1 = K
      · simp [canonical, hj]
        exact mul_nonneg ht (terminal_nonneg hg0 hk hd)
      · simp only [canonical, hlt, he, hlt', hj, ite_false, le_refl]

/-- For at least three terms and positive theta, the first threshold is sharp. -/
lemma canonical_antitone_iff (theta g delta : ℝ) (K : ℕ)
    (ht : 0 < theta) (hg : 0 < g) (hd : 0 ≤ delta) (hd1 : delta ≤ 1) (hK : 3 ≤ K) :
    Antitone (canonical theta g delta K) ↔ threshold 0 ≤ g := by
  constructor
  · intro h
    by_contra! hlt
    have hs := (threshold_step_sign 0).1 g hg hlt
    norm_num at hs
    have hc := h (show (0:ℕ) ≤ 1 by omega)
    have h0 : 1 < K := by omega
    have h1 : 2 < K := by omega
    simp [canonical, h0, h1] at hc
    exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_left hs ht)
  · intro h
    exact canonical_antitone theta g delta K ht.le h hd hd1 (by omega)

#print axioms unique_mode
#print axioms tie_mode
#print axioms canonical_antitone
#print axioms canonical_antitone_iff
end LuriaDelbruck
