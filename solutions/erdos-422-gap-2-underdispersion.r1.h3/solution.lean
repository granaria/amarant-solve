/-
  Amarant Solve — Gap 2.3 (Global Obstructions for erdos-422-gap-2-underdispersion)
  1. Unconditional floor: 3 * S_Q(N) <= N^2 + C_0 * N, mu >= 3/2, liminf Q(n)/n <= 1/2.
  2. Destruction of the Module 95 Satz 11 mu = 3/2 barrier under ONLY Q(n) >= alpha * n:
     (3 - alpha) * S_Q(N) <= (1 - alpha/2) * N^2 + C * N and mu >= (3 - alpha)/(2 - alpha) > 3/2.
  3. Exact dual packing conservation law Delta_Q(2K) + Delta_R'(2K) = K forcing
     anti-simultaneous underdispersion and linear dual-address overdispersion overdispR.
  4. Integer Gap 2 master bridge on R3_34_scaled.

  Author:  Dr.Jo
  Version: 14 December 2026
  Lean:    Lean 4.28.0 + Mathlib (complete machine-checked proof, standard heartbeats).
-/

import Mathlib

open scoped BigOperators
open Finset

namespace Amarant.Gap2

/-- Universelles Grad-3-Zertifikat `R_3^(3,4)(c) = -(c - 1)(c - 3)(c - 4) / 12`,
    exakt ganzzahlig mit Faktor `12` skaliert (Target Skeleton). -/
def R3_34_scaled (c : Nat) : Int :=
  -((c : Int) - 1) * ((c : Int) - 3) * ((c : Int) - 4)

/-- Präfix-Vielfachheit `c_f(N, m) = #{k ∈ [1..N] | f k = m}`. -/
def multQ (f : ℕ → ℕ) (N m : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun k => f k = m)).card

/-- Duale Adressabbildung `R'(k) = k + 1 - Q(k) = a_{k+1}`. -/
def Rshift (Q : ℕ → ℕ) (k : ℕ) : ℕ :=
  k + 1 - Q k

/-- Präfixsumme `S_f(N) = ∑_{k=1}^N f(k)`. -/
def sumF (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 N, f k

/-- Kumulative Trefferzahl `F_N(M) = #{k ∈ [1..N] | Q(k) < M}`. -/
def cumHit (Q : ℕ → ℕ) (N M : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun k => Q k < M)).card

/-- Schließlich legale globale Hofstadter-`Q`-Folge ab Schwelle `N0 ≥ 3`. -/
def IsTailLegalHofstadter (Q : ℕ → ℕ) (N0 : ℕ) : Prop :=
  3 ≤ N0 ∧
  (∀ k : ℕ, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) ∧
  (∀ k : ℕ, 3 ≤ k → Q k < k) ∧
  (∀ n : ℕ, N0 ≤ n → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2)))

/-- Klassische globale Hofstadter-`Q`-Folge (`Q(1) = Q(2) = 1`, `N0 = 3`). -/
def IsClassicalGlobalHofstadter (Q : ℕ → ℕ) : Prop :=
  Q 1 = 1 ∧ Q 2 = 1 ∧ IsTailLegalHofstadter Q 3

/-- Packungsdefizit unterhalb `K` bei Abschneidung `2K`:
    `∑_{v=1}^K (2 - c_f(2K, v)) (K - v)`. -/
def packDeficit (f : ℕ → ℕ) (K : ℕ) : ℤ :=
  ∑ v ∈ Finset.Icc 1 K, (2 - (multQ f (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ))

/-- Packungsüberschwinger oberhalb `K` bei Abschneidung `2K`:
    `∑_{v=K+1}^{2K} c_f(2K, v) (v - K)`. -/
def packOvershoot (f : ℕ → ℕ) (K : ℕ) : ℤ :=
  ∑ v ∈ Finset.Icc (K + 1) (2 * K), (multQ f (2 * K) v : ℤ) * ((v : ℤ) - (K : ℤ))

/-- Überdispersionssumme oberhalb Multiplizität `2` der dualen Adressabbildung `R'`:
    `∑_{j=1}^K (c_{R'}(2K, j) - 2)_+`. -/
def overdispR (Q : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 K, (multQ (Rshift Q) (2 * K) j - 2)

/-! ### Hilfslemmata für Summen und Elementaridentitäten -/

private lemma sum_Icc_id_two (N : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 N, k = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    linarith

private lemma sum_Icc_id_int (N : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 N, (k : ℤ) = (N : ℤ) * ((N : ℤ) + 1) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (sum_Icc_id_two N)
  push_cast at h
  exact h

private lemma sum_Icc_id_real (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (sum_Icc_id_two N)
  push_cast at h
  linarith

private lemma sum_multQ_eq_card (f : ℕ → ℕ) (N M : ℕ)
    (hmap : ∀ k ∈ Finset.Icc 1 N, f k ∈ Finset.Icc 1 M) :
    ∑ v ∈ Finset.Icc 1 M, multQ f N v = N := by
  simp only [multQ]
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 N) (t := Finset.Icc 1 M)
    (f := f) (fun k hk => hmap k (Finset.mem_coe.mp hk))
  rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at h
  exact h.symm

private lemma sum_multQ_mul_eq_sumF (f : ℕ → ℕ) (N M : ℕ)
    (hmap : ∀ k ∈ Finset.Icc 1 N, f k ∈ Finset.Icc 1 M) :
    ∑ v ∈ Finset.Icc 1 M, multQ f N v * v = sumF f N := by
  dsimp only [sumF]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N) (t := Finset.Icc 1 M)
    (g := f) (f := f) hmap]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = v), f k =
      ∑ _k ∈ (Finset.Icc 1 N).filter (fun k => f k = v), v :=
    Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
  rw [hconst, Finset.sum_const, smul_eq_mul, multQ]

private lemma r3_34_nonpos_of_pos (c : ℕ) (hc : 1 ≤ c) : R3_34_scaled c ≤ 0 := by
  unfold R3_34_scaled
  by_cases hc1 : c = 1
  · subst hc1; norm_num
  · by_cases hc2 : c = 2
    · subst hc2; norm_num
    · by_cases hc3 : c = 3
      · subst hc3; norm_num
      · by_cases hc4 : c = 4
        · subst hc4; norm_num
        · have hprod : 0 ≤ ((c : ℤ) - 1) * ((c : ℤ) - 3) * ((c : ℤ) - 4) :=
            mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
          linarith

/-! ### Hilfslemmata für globale Energie-, Layer-Cake- und Belegungs-Obstruktionen (Sätze 3–4) -/

/-- Exakte Layer-Cake-Untergrenze aus globaler Belegungsschranke `F_N(M) ≤ μ M + C`. -/
private lemma sumF_lower_from_occupancy_bound
    (Q : ℕ → ℕ) (μ C : ℝ) (M0 : ℕ) (hμ : 0 < μ)
    (hF : ∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) :
    ∃ D : ℝ, ∀ N : ℕ, (N : ℝ) ^ 2 / (2 * μ) - D * (N : ℝ) - D ≤ (sumF Q N : ℝ) := by
  set Cpos : ℝ := max 0 C
  set D : ℝ := (M0 : ℝ) + Cpos / μ + 2 + μ + Cpos
  refine ⟨D, fun N => ?_⟩
  set M : ℕ := Nat.floor ((N : ℝ) / μ)
  have hlayer_nat : ∑ m ∈ Finset.Icc 1 M, ((Finset.Icc 1 N).filter (fun k => m ≤ Q k)).card ≤
      sumF Q N := by
    have hswap : ∑ m ∈ Finset.Icc 1 M, ((Finset.Icc 1 N).filter (fun k => m ≤ Q k)).card =
        ∑ k ∈ Finset.Icc 1 N, ((Finset.Icc 1 M).filter (fun m => m ≤ Q k)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    dsimp only [sumF]
    refine Finset.sum_le_sum fun k _ => ?_
    have hsub : (Finset.Icc 1 M).filter (fun m => m ≤ Q k) ⊆ Finset.Icc 1 (Q k) := by
      intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
    calc ((Finset.Icc 1 M).filter (fun m => m ≤ Q k)).card
        ≤ (Finset.Icc 1 (Q k)).card := Finset.card_le_card hsub
      _ = Q k := by simp
  have hcomp : ∀ m ∈ Finset.Icc 1 M,
      (((Finset.Icc 1 N).filter (fun k => m ≤ Q k)).card : ℝ) =
        (N : ℝ) - (cumHit Q N m : ℝ) := by
    intro m _
    have hnat : ((Finset.Icc 1 N).filter (fun k => m ≤ Q k)).card + cumHit Q N m = N := by
      dsimp only [cumHit]
      have heq : (Finset.Icc 1 N).filter (fun k => Q k < m) =
          (Finset.Icc 1 N).filter (fun k => ¬ (m ≤ Q k)) := by
        congr 1; ext k; simp [not_le]
      rw [heq, Finset.card_filter_add_card_filter_not]; simp
    have hR : (((Finset.Icc 1 N).filter (fun k => m ≤ Q k)).card : ℝ) + (cumHit Q N m : ℝ) =
        (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hlayer : (M : ℝ) * (N : ℝ) - ∑ m ∈ Finset.Icc 1 M, (cumHit Q N m : ℝ) ≤ (sumF Q N : ℝ) := by
    have h1 : (∑ m ∈ Finset.Icc 1 M, (((Finset.Icc 1 N).filter (fun k => m ≤ Q k)).card : ℝ)) ≤
        (sumF Q N : ℝ) := by exact_mod_cast hlayer_nat
    rw [Finset.sum_congr rfl hcomp, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show M + 1 - 1 = M by omega, nsmul_eq_mul] at h1
    exact h1
  have hcum_pt : ∀ m ∈ Finset.Icc 1 M,
      (cumHit Q N m : ℝ) ≤ (if m < M0 then (N : ℝ) else 0) + μ * (m : ℝ) + Cpos := by
    intro m _
    by_cases hm : m < M0
    · simp only [hm, ↓reduceIte]
      have hleN : cumHit Q N m ≤ N := by
        dsimp only [cumHit]
        calc ((Finset.Icc 1 N).filter (fun k => Q k < m)).card
            ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
          _ = N := by simp
      have hleNR : (cumHit Q N m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
      have hμm : 0 ≤ μ * (m : ℝ) := by positivity
      have hC0 : 0 ≤ Cpos := le_max_left 0 C
      linarith
    · simp only [hm, ↓reduceIte, zero_add]
      have hbd := hF m (by omega) N
      have hC : C ≤ Cpos := le_max_right 0 C
      linarith
  have hsum_cum : ∑ m ∈ Finset.Icc 1 M, (cumHit Q N m : ℝ) ≤
      (M0 : ℝ) * (N : ℝ) + μ * ((M : ℝ) * ((M : ℝ) + 1) / 2) + Cpos * (M : ℝ) := by
    have hs := Finset.sum_le_sum hcum_pt
    have hsplit : ∑ m ∈ Finset.Icc 1 M, ((if m < M0 then (N : ℝ) else 0) + μ * (m : ℝ) + Cpos) =
        (∑ m ∈ Finset.Icc 1 M, if m < M0 then (N : ℝ) else 0) +
        μ * (∑ m ∈ Finset.Icc 1 M, (m : ℝ)) + Cpos * (M : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
      ring
    rw [hsplit, sum_Icc_id_real M] at hs
    have hhead : ∑ m ∈ Finset.Icc 1 M, (if m < M0 then (N : ℝ) else 0) ≤ (M0 : ℝ) * (N : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have hsub : (Finset.Icc 1 M).filter (fun m => m < M0) ⊆ Finset.range M0 := fun m hm => by
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2
      have hcard : (((Finset.Icc 1 M).filter (fun m => m < M0)).card : ℝ) ≤ (M0 : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg N)
    linarith
  have hM_le : (M : ℝ) ≤ (N : ℝ) / μ := Nat.floor_le (by positivity)
  have hM_gt : (N : ℝ) / μ - 1 < (M : ℝ) := Nat.sub_one_lt_floor ((N : ℝ) / μ)
  have hμM_le : μ * (M : ℝ) ≤ (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM_le hμ.le
    have hne : μ ≠ 0 := ne_of_gt hμ
    field_simp [hne] at h1
    exact h1
  have hμM_gt : (N : ℝ) - μ < μ * (M : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hM_gt hμ
    have hne : μ ≠ 0 := ne_of_gt hμ
    field_simp [hne] at h1
    linarith
  have hquad : (N : ℝ) ^ 2 / (2 * μ) - μ / 2 ≤ (M : ℝ) * (N : ℝ) - μ * (M : ℝ) ^ 2 / 2 := by
    have hdiff : |μ * (M : ℝ) - (N : ℝ)| ≤ μ := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsq_le : (μ * (M : ℝ) - (N : ℝ)) ^ 2 ≤ μ ^ 2 := by
      exact sq_le_sq.mpr (by rw [abs_of_pos hμ]; exact hdiff)
    have hne : μ ≠ 0 := ne_of_gt hμ
    have hid : (N : ℝ) ^ 2 / (2 * μ) - ((M : ℝ) * (N : ℝ) - μ * (M : ℝ) ^ 2 / 2) =
        (μ * (M : ℝ) - (N : ℝ)) ^ 2 / (2 * μ) := by
      field_simp [hne]; ring
    have hdiv : (μ * (M : ℝ) - (N : ℝ)) ^ 2 / (2 * μ) ≤ μ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hμM_half : μ * (M : ℝ) / 2 ≤ (N : ℝ) / 2 := by linarith
  have hCM : Cpos * (M : ℝ) ≤ (Cpos / μ) * (N : ℝ) := by
    have hC0 : 0 ≤ Cpos := le_max_left 0 C
    calc Cpos * (M : ℝ) ≤ Cpos * ((N : ℝ) / μ) := mul_le_mul_of_nonneg_left hM_le hC0
      _ = (Cpos / μ) * (N : ℝ) := by ring
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hM0_nn : (0 : ℝ) ≤ (M0 : ℝ) := Nat.cast_nonneg M0
  have hCpos_nn : 0 ≤ Cpos := le_max_left 0 C
  have hCdiv_nn : 0 ≤ Cpos / μ := div_nonneg hCpos_nn hμ.le
  dsimp only [D]
  nlinarith only [hlayer, hsum_cum, hquad, hμM_half, hCM, hN0, hM0_nn, hCpos_nn, hCdiv_nn, hμ]

/-- Exakte Dual-Rand-Identität für jede schließlich legale Hofstadter-Folge (`N ≥ N0`). -/
private lemma exact_dual_boundary_tail
    (Q : ℕ → ℕ) (N0 N : ℕ) (hQ : IsTailLegalHofstadter Q N0) (hN : N0 ≤ N) :
    3 * (sumF Q N : ℤ) +
      ∑ n ∈ Finset.Icc N0 N,
        ((Rshift Q (n - Q (n - 1)) : ℤ) + (Rshift Q (n - Q (n - 2)) : ℤ)) =
      (N : ℤ) * ((N : ℤ) + 3) + (Q (N - 1) : ℤ) + 2 * (Q N : ℤ) +
      3 * (sumF Q (N0 - 1) : ℤ) - (Q (N0 - 2) : ℤ) - 2 * (Q (N0 - 1) : ℤ) -
      ((N0 - 1 : ℕ) : ℤ) * (((N0 - 1 : ℕ) : ℤ) + 3) := by
  rcases hQ with ⟨hN0, hbd, hlt, hrec⟩
  have hpt : ∀ n ∈ Finset.Icc N0 N,
      (Q n : ℤ) + (Q (n - 1) : ℤ) + (Q (n - 2) : ℤ) +
        ((Rshift Q (n - Q (n - 1)) : ℤ) + (Rshift Q (n - Q (n - 2)) : ℤ)) =
      2 * (n : ℤ) + 2 := by
    intro n hn
    have hn_ge : N0 ≤ n := (Finset.mem_Icc.mp hn).1
    have hq1 : Q (n - 1) < n := by
      by_cases h1 : 3 ≤ n - 1
      · exact lt_trans (hlt (n - 1) h1) (by omega)
      · have := (hbd (n - 1) (by omega)).2; omega
    have hq2 : Q (n - 2) < n := by
      by_cases h2 : 3 ≤ n - 2
      · exact lt_trans (hlt (n - 2) h2) (by omega)
      · have := (hbd (n - 2) (by omega)).2; omega
    have ha_pos : 1 ≤ n - Q (n - 1) := by omega
    have hb_pos : 1 ≤ n - Q (n - 2) := by omega
    have hqa_le : Q (n - Q (n - 1)) ≤ n - Q (n - 1) := (hbd _ ha_pos).2
    have hqb_le : Q (n - Q (n - 2)) ≤ n - Q (n - 2) := (hbd _ hb_pos).2
    have hrecn := hrec n hn_ge
    dsimp only [Rshift]
    omega
  have hsum_pt := Finset.sum_congr (s₁ := Finset.Icc N0 N) rfl hpt
  have hsum_rhs : ∑ n ∈ Finset.Icc N0 N, (2 * (n : ℤ) + 2) =
      (N : ℤ) * ((N : ℤ) + 3) - ((N0 - 1 : ℕ) : ℤ) * (((N0 - 1 : ℕ) : ℤ) + 3) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N0 - 1) ∪ Finset.Icc N0 N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N0 - 1)) (Finset.Icc N0 N) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have htot : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, (2 * (n : ℤ) + 2) = (M : ℤ) * ((M : ℤ) + 3) := by
      intro M
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_id_int M, Finset.sum_const,
          Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
      ring
    have h1 := htot N
    rw [hsplit, Finset.sum_union hdisj, htot (N0 - 1)] at h1
    linarith
  have hQ0 : ∑ n ∈ Finset.Icc N0 N, (Q n : ℤ) = (sumF Q N : ℤ) - (sumF Q (N0 - 1) : ℤ) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N0 - 1) ∪ Finset.Icc N0 N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N0 - 1)) (Finset.Icc N0 N) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hnat : sumF Q N = sumF Q (N0 - 1) + ∑ n ∈ Finset.Icc N0 N, Q n := by
      dsimp only [sumF]; rw [hsplit, Finset.sum_union hdisj]
    have hZ : (sumF Q N : ℤ) = (sumF Q (N0 - 1) : ℤ) + ∑ n ∈ Finset.Icc N0 N, (Q n : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hQ1 : ∑ n ∈ Finset.Icc N0 N, (Q (n - 1) : ℤ) =
      (sumF Q N : ℤ) - (Q N : ℤ) - (sumF Q (N0 - 1) : ℤ) + (Q (N0 - 1) : ℤ) := by
    have hbij : ∑ n ∈ Finset.Icc N0 N, (Q (n - 1) : ℤ) =
        ∑ k ∈ Finset.Icc (N0 - 1) (N - 1), (Q k : ℤ) :=
      Finset.sum_bij (fun n _ => n - 1)
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun _ h1 _ h2 h => by (try dsimp only at h); simp only [Finset.mem_Icc] at h1 h2; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega), by (try dsimp only); omega⟩)
        (fun _ _ => rfl)
    have h1 : Finset.Icc (N0 - 1) (N - 1) = insert (N0 - 1) (Finset.Icc N0 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc N0 N = insert N (Finset.Icc N0 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hni1 : N0 - 1 ∉ Finset.Icc N0 (N - 1) := by simp only [Finset.mem_Icc]; omega
    have hni2 : N ∉ Finset.Icc N0 (N - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hbij, h1, Finset.sum_insert hni1]
    have h3 : ∑ k ∈ Finset.Icc N0 N, (Q k : ℤ) =
        (Q N : ℤ) + ∑ k ∈ Finset.Icc N0 (N - 1), (Q k : ℤ) := by
      rw [h2, Finset.sum_insert hni2]
    linarith [hQ0, h3]
  have hQ2 : ∑ n ∈ Finset.Icc N0 N, (Q (n - 2) : ℤ) =
      (sumF Q N : ℤ) - (Q N : ℤ) - (Q (N - 1) : ℤ) -
      (sumF Q (N0 - 1) : ℤ) + (Q (N0 - 1) : ℤ) + (Q (N0 - 2) : ℤ) := by
    have hbij : ∑ n ∈ Finset.Icc N0 N, (Q (n - 2) : ℤ) =
        ∑ k ∈ Finset.Icc (N0 - 2) (N - 2), (Q k : ℤ) :=
      Finset.sum_bij (fun n _ => n - 2)
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun _ h1 _ h2 h => by (try dsimp only at h); simp only [Finset.mem_Icc] at h1 h2; omega)
        (fun k hk => ⟨k + 2, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega), by (try dsimp only); omega⟩)
        (fun _ _ => rfl)
    by_cases hNeq : N = N0
    · rw [hNeq] at hbij hQ0 ⊢
      have hL : Finset.Icc (N0 - 2) (N0 - 2) = {N0 - 2} := by ext x; simp
      have hR : Finset.Icc N0 N0 = {N0} := by ext x; simp
      rw [hbij, hL, Finset.sum_singleton]
      rw [hR, Finset.sum_singleton] at hQ0
      linarith
    · have h1 : Finset.Icc (N0 - 2) (N - 2) =
          insert (N0 - 2) (insert (N0 - 1) (Finset.Icc N0 (N - 2))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc N0 N = insert N (insert (N - 1) (Finset.Icc N0 (N - 2))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hni1a : N0 - 2 ∉ insert (N0 - 1) (Finset.Icc N0 (N - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hni1b : N0 - 1 ∉ Finset.Icc N0 (N - 2) := by simp only [Finset.mem_Icc]; omega
      have hni2a : N ∉ insert (N - 1) (Finset.Icc N0 (N - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hni2b : N - 1 ∉ Finset.Icc N0 (N - 2) := by simp only [Finset.mem_Icc]; omega
      rw [hbij, h1, Finset.sum_insert hni1a, Finset.sum_insert hni1b]
      have h3 : ∑ k ∈ Finset.Icc N0 N, (Q k : ℤ) =
          (Q N : ℤ) + (Q (N - 1) : ℤ) + ∑ k ∈ Finset.Icc N0 (N - 2), (Q k : ℤ) := by
        rw [h2, Finset.sum_insert hni2a, Finset.sum_insert hni2b]; ring
      linarith [hQ0, h3]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
  linarith [hsum_pt, hsum_rhs, hQ0, hQ1, hQ2]

/-! ### Satz 3: Unbedingte globale `1/3`-Energiedecke, `3/2`-Belegungsboden & `liminf Q(n)/n ≤ 1/2` -/

/-- **Satz 3 (Unbedingte globale Obstruktionen — ohne jede Unter- oder Obergrenze an `Q`):**
    Für jede schließlich legale Hofstadter-`Q`-Folge (`IsTailLegalHofstadter Q N0`):
    1. **Unbedingte `1/3`-Energiedecke:** `3 S_Q(N) ≤ N^2 + C_0 N` für alle `N ≥ N0`.
    2. **Unbedingter `3/2`-Belegungsboden (ohne `Q(n) ≥ α n`!):** Jede globale Belegungsschranke
       `F_N(M) ≤ μ M + C` (`∀ M ≥ M0, ∀ N`) erzwingt unbedingt `3 / 2 ≤ μ`.
    3. **Unbedingtes `liminf Q(n)/n ≤ 1/2` (ohne `β < 1`-Annahme!):** Für kein `γ > 1/2` und kein
       `N1` gilt `∀ k ≥ N1, γ k ≤ Q k`. -/
theorem satz3_unconditional_global_occupancy_floor_and_liminf_half
    (Q : ℕ → ℕ) (N0 : ℕ) (hQ : IsTailLegalHofstadter Q N0) :
    (∃ C0 : ℝ, ∀ N, N0 ≤ N → 3 * (sumF Q N : ℝ) ≤ (N : ℝ) ^ 2 + C0 * (N : ℝ)) ∧
    (∀ (μ C : ℝ) (M0 : ℕ), 0 < μ →
      (∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
      3 / 2 ≤ μ) ∧
    (∀ (γ : ℝ) (N1 : ℕ), 1 / 2 < γ → ¬ (∀ k : ℕ, N1 ≤ k → γ * (k : ℝ) ≤ (Q k : ℝ))) := by
  have hN0_ge : 3 ≤ N0 := hQ.1
  have hceil : ∃ C0 : ℝ, ∀ N, N0 ≤ N → 3 * (sumF Q N : ℝ) ≤ (N : ℝ) ^ 2 + C0 * (N : ℝ) := by
    refine ⟨6 + 3 * (sumF Q (N0 - 1) : ℝ), fun N hN => ?_⟩
    have hex := exact_dual_boundary_tail Q N0 N hQ hN
    have hW_nn : (0 : ℤ) ≤ ∑ n ∈ Finset.Icc N0 N,
        ((Rshift Q (n - Q (n - 1)) : ℤ) + (Rshift Q (n - Q (n - 2)) : ℤ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hQN : (Q N : ℤ) ≤ (N : ℤ) := by exact_mod_cast (hQ.2.1 N (by omega)).2
    have hQN1 : (Q (N - 1) : ℤ) ≤ (N : ℤ) := by
      have h := (hQ.2.1 (N - 1) (by omega)).2; omega
    have h1 : 3 * (sumF Q N : ℤ) ≤
        (N : ℤ) ^ 2 + 6 * (N : ℤ) + 3 * (sumF Q (N0 - 1) : ℤ) := by
      have hnonneg : (0 : ℤ) ≤ ((N0 - 1 : ℕ) : ℤ) * (((N0 - 1 : ℕ) : ℤ) + 3) := by positivity
      have hq1 : (0 : ℤ) ≤ (Q (N0 - 2) : ℤ) := Nat.cast_nonneg _
      have hq2 : (0 : ℤ) ≤ (Q (N0 - 1) : ℤ) := Nat.cast_nonneg _
      nlinarith only [hex, hW_nn, hQN, hQN1, hnonneg, hq1, hq2]
    have h1R : 3 * (sumF Q N : ℝ) ≤
        (N : ℝ) ^ 2 + 6 * (N : ℝ) + 3 * (sumF Q (N0 - 1) : ℝ) := by exact_mod_cast h1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hSnn : (0 : ℝ) ≤ (sumF Q (N0 - 1) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1R, hN1, hSnn]
  refine ⟨hceil, ?_, ?_⟩
  · -- Teil 2: Unbedingter 3/2-Belegungsboden
    intro μ C M0 hμ hF
    rcases hceil with ⟨C0, hC0⟩
    rcases sumF_lower_from_occupancy_bound Q μ C M0 hμ hF with ⟨D, hD⟩
    by_contra hlt
    push_neg at hlt
    have hgap : 0 < 3 / (2 * μ) - 1 := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt
      (max (N0 : ℝ) ((C0 + 3 * D + 3 * |D| + 1) / (3 / (2 * μ) - 1) + 1))
    have hNN0 : N0 ≤ N := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hN)
    have hNbig : (C0 + 3 * D + 3 * |D| + 1) / (3 / (2 * μ) - 1) + 1 < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hu := hC0 N hNN0
    have hl := hD N
    have hrew : 3 * ((N : ℝ) ^ 2 / (2 * μ)) = (3 / (2 * μ)) * (N : ℝ) ^ 2 := by ring
    have h3l : (3 / (2 * μ)) * (N : ℝ) ^ 2 - 3 * D * (N : ℝ) - 3 * D ≤ 3 * (sumF Q N : ℝ) := by
      rw [← hrew]; linarith
    have hDabs : 3 * D ≤ 3 * |D| * (N : ℝ) := by
      have h1 : D ≤ |D| := le_abs_self D
      have h2 : 0 ≤ |D| := abs_nonneg D
      nlinarith only [h1, h2, hN1]
    have hlin : (3 / (2 * μ) - 1) * (N : ℝ) ^ 2 ≤ (C0 + 3 * D + 3 * |D|) * (N : ℝ) := by
      nlinarith only [hu, h3l, hDabs]
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hdiv : (3 / (2 * μ) - 1) * (N : ℝ) ≤ C0 + 3 * D + 3 * |D| := by
      nlinarith only [hlin, hNpos]
    have hcontr : C0 + 3 * D + 3 * |D| + 1 < (3 / (2 * μ) - 1) * (N : ℝ) := by
      have h1 : (C0 + 3 * D + 3 * |D| + 1) / (3 / (2 * μ) - 1) < (N : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hgap).mp h1
      linarith
    linarith
  · -- Teil 3: Unbedingtes liminf Q(n)/n ≤ 1/2 (Selbst-Bootstrapping ohne β < 1!)
    intro γ N1 hγ hlb
    rcases hQ with ⟨hN0, hbd, hlt, hrec⟩
    have hγ1 : γ ≤ 1 := by
      have h1 := hlb (max N1 1) (le_max_left _ _)
      have h2 : (Q (max N1 1) : ℝ) ≤ ((max N1 1 : ℕ) : ℝ) :=
        by exact_mod_cast (hbd _ (le_max_right _ _)).2
      have hpos : (0 : ℝ) < ((max N1 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < max N1 1 by omega)
      nlinarith only [h1, h2, hpos]
    set r : ℝ := (2 * (1 - γ) + 1) / 2
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_gt : 2 * (1 - γ) < r := by dsimp only [r]; linarith
    have hstep1 : ∃ M1 : ℕ, ∀ n, M1 ≤ n → (Q n : ℝ) ≤ r * (n : ℝ) := by
      obtain ⟨M1, hM1⟩ := exists_nat_gt
        (max ((max N0 (N1 + 2) : ℕ) : ℝ) (3 * γ / (r - 2 * (1 - γ)) + 1))
      refine ⟨M1, fun n hn => ?_⟩
      have hn_ge : max N0 (N1 + 2) ≤ n := by
        have : ((max N0 (N1 + 2) : ℕ) : ℝ) < (M1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM1
        have : max N0 (N1 + 2) < M1 := by exact_mod_cast this
        omega
      have hn_big : 3 * γ / (r - 2 * (1 - γ)) < (n : ℝ) := by
        have h1 : 3 * γ / (r - 2 * (1 - γ)) + 1 < (M1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM1
        have h2 : (M1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hq1_lt : Q (n - 1) < n := by
        by_cases h3 : 3 ≤ n - 1
        · exact lt_trans (hlt (n - 1) h3) (by omega)
        · have := (hbd (n - 1) (by omega)).2; omega
      have hq2_lt : Q (n - 2) < n := by
        by_cases h3 : 3 ≤ n - 2
        · exact lt_trans (hlt (n - 2) h3) (by omega)
        · have := (hbd (n - 2) (by omega)).2; omega
      have hqa : Q (n - Q (n - 1)) ≤ n - Q (n - 1) := (hbd _ (by omega)).2
      have hqb : Q (n - Q (n - 2)) ≤ n - Q (n - 2) := (hbd _ (by omega)).2
      have hqsum : Q n + Q (n - 1) + Q (n - 2) ≤ 2 * n := by
        have := hrec n (by omega); omega
      have hqsumR : (Q n : ℝ) + (Q (n - 1) : ℝ) + (Q (n - 2) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast hqsum
      have hlb1 := hlb (n - 1) (by omega)
      have hlb2 := hlb (n - 2) (by omega)
      have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hn2R : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      rw [hn1R] at hlb1; rw [hn2R] at hlb2
      have hmul : 3 * γ < (r - 2 * (1 - γ)) * (n : ℝ) := by
        have h := (div_lt_iff₀ (by linarith : 0 < r - 2 * (1 - γ))).mp hn_big
        linarith
      linarith
    rcases hstep1 with ⟨M1, hM1⟩
    have hiter : ∀ t : ℕ, ∃ Mt : ℕ, ∀ n, Mt ≤ n → (Q n : ℝ) ≤ r ^ (t + 1) * (n : ℝ) := by
      intro t
      induction t with
      | zero => exact ⟨M1, fun n hn => by simpa using hM1 n hn⟩
      | succ t ih =>
        rcases ih with ⟨Mt, hMt⟩
        set B : ℝ := max (max ((max N0 (max (N1 + 2) (M1 + 2)) : ℕ) : ℝ)
            (((Mt : ℝ) + 2) / (1 - r) + 2))
            (3 * γ / (r - 2 * (1 - γ)) + 2)
        obtain ⟨Mt1, hMt1⟩ := exists_nat_gt B
        refine ⟨Mt1, fun n hn => ?_⟩
        have hnR : B < (n : ℝ) := lt_of_lt_of_le hMt1 (by exact_mod_cast hn)
        have hB1 : ((max N0 (max (N1 + 2) (M1 + 2)) : ℕ) : ℝ) ≤ B :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have hB2 : ((Mt : ℝ) + 2) / (1 - r) + 2 ≤ B :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        have hB3 : 3 * γ / (r - 2 * (1 - γ)) + 2 ≤ B :=
          le_max_right _ _
        have hn_ge : max N0 (max (N1 + 2) (M1 + 2)) ≤ n := by
          have : ((max N0 (max (N1 + 2) (M1 + 2)) : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt hB1 hnR
          exact_mod_cast le_of_lt this
        have hq1_le := hM1 (n - 1) (by omega)
        have hq2_le := hM1 (n - 2) (by omega)
        have hq1_lt : Q (n - 1) < n := by
          by_cases h3 : 3 ≤ n - 1
          · exact lt_trans (hlt (n - 1) h3) (by omega)
          · have := (hbd (n - 1) (by omega)).2; omega
        have hq2_lt : Q (n - 2) < n := by
          by_cases h3 : 3 ≤ n - 2
          · exact lt_trans (hlt (n - 2) h3) (by omega)
          · have := (hbd (n - 2) (by omega)).2; omega
        have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have hn2R : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        rw [hn1R] at hq1_le; rw [hn2R] at hq2_le
        have hMt_mul : (Mt : ℝ) + 2 < (1 - r) * (n : ℝ) := by
          have h1 : ((Mt : ℝ) + 2) / (1 - r) < (n : ℝ) := by linarith
          have h2 := (div_lt_iff₀ (by linarith : 0 < 1 - r)).mp h1
          linarith
        have ha_ge : Mt ≤ n - Q (n - 1) := by
          have hsub : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) :=
            Nat.cast_sub (le_of_lt hq1_lt)
          have hgt : (Mt : ℝ) < ((n - Q (n - 1) : ℕ) : ℝ) := by rw [hsub]; linarith
          exact_mod_cast le_of_lt hgt
        have hb_ge : Mt ≤ n - Q (n - 2) := by
          have hsub : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) :=
            Nat.cast_sub (le_of_lt hq2_lt)
          have hgt : (Mt : ℝ) < ((n - Q (n - 2) : ℕ) : ℝ) := by rw [hsub]; linarith
          exact_mod_cast le_of_lt hgt
        have hqa := hMt (n - Q (n - 1)) ha_ge
        have hqb := hMt (n - Q (n - 2)) hb_ge
        have hrecR : (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := by
          exact_mod_cast hrec n (by omega)
        have haR : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) :=
          Nat.cast_sub (le_of_lt hq1_lt)
        have hbR : ((n - Q (n - 2) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 2) : ℝ) :=
          Nat.cast_sub (le_of_lt hq2_lt)
        rw [haR] at hqa; rw [hbR] at hqb
        have hlb1 := hlb (n - 1) (by omega)
        have hlb2 := hlb (n - 2) (by omega)
        rw [hn1R] at hlb1; rw [hn2R] at hlb2
        have h3mul : 3 * γ < (r - 2 * (1 - γ)) * (n : ℝ) := by
          have h1 : 3 * γ / (r - 2 * (1 - γ)) < (n : ℝ) := by linarith
          have h2 := (div_lt_iff₀ (by linarith : 0 < r - 2 * (1 - γ))).mp h1
          linarith
        have hab_le : ((n : ℝ) - (Q (n - 1) : ℝ)) + ((n : ℝ) - (Q (n - 2) : ℝ)) ≤ r * (n : ℝ) := by
          linarith
        have hrp_nn : 0 ≤ r ^ (t + 1) := pow_nonneg hr_pos.le _
        have hpow_step : r ^ (t + 2) = r ^ (t + 1) * r := by ring
        calc (Q n : ℝ) = (Q (n - Q (n - 1)) : ℝ) + (Q (n - Q (n - 2)) : ℝ) := hrecR
          _ ≤ r ^ (t + 1) * ((n : ℝ) - (Q (n - 1) : ℝ)) +
              r ^ (t + 1) * ((n : ℝ) - (Q (n - 2) : ℝ)) := add_le_add hqa hqb
          _ = r ^ (t + 1) * (((n : ℝ) - (Q (n - 1) : ℝ)) + ((n : ℝ) - (Q (n - 2) : ℝ))) := by ring
          _ ≤ r ^ (t + 1) * (r * (n : ℝ)) := mul_le_mul_of_nonneg_left hab_le hrp_nn
          _ = r ^ (t + 2) * (n : ℝ) := by rw [hpow_step]; ring
    have htend : Filter.Tendsto (fun t : ℕ => r ^ (t + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).comp (Filter.tendsto_add_atTop_nat 1)
    have hev : ∀ᶠ t in Filter.atTop, r ^ (t + 1) < γ :=
      htend.eventually (gt_mem_nhds (by linarith))
    rcases Filter.eventually_atTop.mp hev with ⟨t, ht⟩
    have hrt : r ^ (t + 1) < γ := ht t le_rfl
    rcases hiter t with ⟨Mt, hMt⟩
    set n := max (max Mt N1) 1
    have h1 := hlb n (le_trans (le_max_right Mt N1) (le_max_left _ _))
    have h2 := hMt n (le_trans (le_max_left Mt N1) (le_max_left _ _))
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [h1, h2, hrt, hnpos]

/-! ### Satz 4: Zerstörung der Modul-95-Satz-11-Barriere (`μ = 3/2`) unter bloßer Untergrenze `Q(n) ≥ α n` -/

/-- **Satz 4 (Direkte Zerstörung der Modul-95-Satz-11-Barriere `(1/2)δ_1 + (1/2)δ_2` unter `Q(n) ≥ α n`):**
    1. **Exakte 2-Schritt-Nachbar-Dual-Gap-Identität:** Für jedes `k ≥ N0` gilt
       `R'(k) + R'(k + 1) = Q(k + 2) + R'(a_{k+2}) + R'(b_{k+2}) - 3 ≥ Q(k + 2) - 1`.
    2. **Gepaarte Refraktär-Energiedecke (nur `Q(k) ≥ α k`, KEINE Obergrenze `Q(k) ≤ (1 - α)k`!):**
       Paarung von `b_n = a_{n-1} + 1` liefert für alle `N ≥ N0 + 2`:
       `(3 - α) S_Q(N) ≤ (1 - α / 2) N^2 + C N`, also `limsup S_Q(N)/N^2 ≤ (2 - α)/(6 - 2α) < 1/3`.
    3. **Strikter Ausschluss von `μ = 3/2`:** Unter `Q(k) ≥ α k` (`0 < α ≤ 1`) erzwingt jede globale
       Belegungsschranke `F_N(M) ≤ μ M + C` unbedingt **`(3 - α) / (2 - α) ≤ μ`** (strikt `> 3/2`),
       und widerlegt somit die globale Modul-95-Satz-11-Barriere `μ = 3/2`! -/
theorem satz4_linear_lower_bound_destroys_module95_satz11_barrier
    (Q : ℕ → ℕ) (N0 : ℕ) (hQ : IsTailLegalHofstadter Q N0) :
    -- Teil 1: Exakte 2-Schritt-Nachbar-Dual-Gap-Identität
    (∀ k : ℕ, N0 ≤ k →
      (Rshift Q k : ℤ) + (Rshift Q (k + 1) : ℤ) =
        (Q (k + 2) : ℤ) +
        (Rshift Q (k + 2 - Q (k + 1)) : ℤ) +
        (Rshift Q (k + 2 - Q k) : ℤ) - 3 ∧
      (Q (k + 2) : ℤ) - 1 ≤ (Rshift Q k : ℤ) + (Rshift Q (k + 1) : ℤ)) ∧
    -- Teil 2: Gepaarte Refraktär-Energiedecke unter bloßer linearer Untergrenze Q(k) ≥ α k
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
      ∃ C : ℝ, ∀ N : ℕ, N0 + 2 ≤ N →
        (3 - α) * (sumF Q N : ℝ) ≤ (1 - α / 2) * (N : ℝ) ^ 2 + C * (N : ℝ)) ∧
    -- Teil 3: Strikter Belegungsboden (3 - α)/(2 - α) > 3/2 & Ausschluss von μ = 3/2
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
      (∀ (μ C : ℝ) (M0 : ℕ), 0 < μ →
        (∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
        (3 - α) / (2 - α) ≤ μ) ∧
      (3 / 2 : ℝ) < (3 - α) / (2 - α) ∧
      ¬ (∃ (C : ℝ) (M0 : ℕ), ∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ) + C)) := by
  have hN0_ge : 3 ≤ N0 := hQ.1
  have hpair_id : ∀ k : ℕ, N0 ≤ k →
      (Rshift Q k : ℤ) + (Rshift Q (k + 1) : ℤ) =
        (Q (k + 2) : ℤ) +
        (Rshift Q (k + 2 - Q (k + 1)) : ℤ) +
        (Rshift Q (k + 2 - Q k) : ℤ) - 3 ∧
      (Q (k + 2) : ℤ) - 1 ≤ (Rshift Q k : ℤ) + (Rshift Q (k + 1) : ℤ) := by
    intro k hk
    rcases hQ with ⟨hN0, hbd, hlt, hrec⟩
    have hqk : Q k < k := hlt k (by omega)
    have hqk1 : Q (k + 1) < k + 1 := hlt (k + 1) (by omega)
    have ha_pos : 1 ≤ k + 2 - Q (k + 1) := by omega
    have hb_pos : 1 ≤ k + 2 - Q k := by omega
    have hqa : Q (k + 2 - Q (k + 1)) ≤ k + 2 - Q (k + 1) := (hbd _ ha_pos).2
    have hqb : Q (k + 2 - Q k) ≤ k + 2 - Q k := (hbd _ hb_pos).2
    have hr := hrec (k + 2) (by omega)
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hr
    dsimp only [Rshift]
    constructor <;> omega
  have henergy : ∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
      ∃ C : ℝ, ∀ N : ℕ, N0 + 2 ≤ N →
        (3 - α) * (sumF Q N : ℝ) ≤ (1 - α / 2) * (N : ℝ) ^ 2 + C * (N : ℝ) := by
    intro α hα0 hα1 hlb
    have hpt_R : ∀ k : ℕ, 1 ≤ k →
        α * (k : ℝ) - ((N0 : ℝ) + 1) ≤ (Rshift Q k : ℝ) + (Rshift Q (k + 1) : ℝ) := by
      intro k hk
      by_cases hkN0 : N0 ≤ k
      · have h1 := (hpair_id k hkN0).2
        have h1R : (Q (k + 2) : ℝ) - 1 ≤ (Rshift Q k : ℝ) + (Rshift Q (k + 1) : ℝ) := by
          exact_mod_cast h1
        have h2 := hlb (k + 2) (by omega)
        push_cast at h2
        have hN0_nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
        nlinarith only [h1R, h2, hα0, hN0_nn]
      · have hk_lt : (k : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (show k ≤ N0 by omega)
        have hnn : (0 : ℝ) ≤ (Rshift Q k : ℝ) + (Rshift Q (k + 1) : ℝ) := by positivity
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hk_lt, hnn, hk_nn, hα1]
    set B0 : ℝ := 3 * (sumF Q (N0 - 1) : ℝ) + (N0 : ℝ) + (N0 : ℝ) ^ 2 + 10
    refine ⟨B0 + (N0 : ℝ) + 10, fun N hN => ?_⟩
    have hex := exact_dual_boundary_tail Q N0 N hQ (by omega)
    have hW_split : ∑ n ∈ Finset.Icc N0 (N - 1),
          ((Rshift Q (n - Q (n - 1)) : ℤ) + (Rshift Q (n - Q (n - 1) + 1) : ℤ)) ≤
        ∑ n ∈ Finset.Icc N0 N,
          ((Rshift Q (n - Q (n - 1)) : ℤ) + (Rshift Q (n - Q (n - 2)) : ℤ)) := by
      have hL1 : ∑ n ∈ Finset.Icc N0 (N - 1), (Rshift Q (n - Q (n - 1)) : ℤ) ≤
          ∑ n ∈ Finset.Icc N0 N, (Rshift Q (n - Q (n - 1)) : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by simp only [Finset.mem_Icc] at hx ⊢; omega)
          (fun _ _ _ => Nat.cast_nonneg _)
      have hL2 : ∑ n ∈ Finset.Icc N0 (N - 1), (Rshift Q (n - Q (n - 1) + 1) : ℤ) =
          ∑ n ∈ Finset.Icc (N0 + 1) N, (Rshift Q (n - Q (n - 2)) : ℤ) := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro a _ b _ h; (try dsimp only at h); omega
        · intro m hm; exact ⟨m - 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hm; omega),
            by (try dsimp only); simp only [Finset.mem_Icc] at hm; omega⟩
        · intro n hn
          have hn' := Finset.mem_Icc.mp hn
          have hq1 : Q (n - 1) ≤ n := by
            have := (hQ.2.1 (n - 1) (by omega)).2; omega
          have heq : n - Q (n - 1) + 1 = n + 1 - Q (n + 1 - 2) := by
            rw [show n + 1 - 2 = n - 1 by omega]; omega
          rw [heq]
      have hL2' : ∑ n ∈ Finset.Icc (N0 + 1) N, (Rshift Q (n - Q (n - 2)) : ℤ) ≤
          ∑ n ∈ Finset.Icc N0 N, (Rshift Q (n - Q (n - 2)) : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by simp only [Finset.mem_Icc] at hx ⊢; omega)
          (fun _ _ _ => Nat.cast_nonneg _)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    have hW_lb : ∑ n ∈ Finset.Icc N0 (N - 1),
          (α * ((n : ℝ) - (Q (n - 1) : ℝ)) - ((N0 : ℝ) + 1)) ≤
        ∑ n ∈ Finset.Icc N0 N,
          ((Rshift Q (n - Q (n - 1)) : ℝ) + (Rshift Q (n - Q (n - 2)) : ℝ)) := by
      have hstep : ∑ n ∈ Finset.Icc N0 (N - 1),
            (α * ((n : ℝ) - (Q (n - 1) : ℝ)) - ((N0 : ℝ) + 1)) ≤
          ∑ n ∈ Finset.Icc N0 (N - 1),
            ((Rshift Q (n - Q (n - 1)) : ℝ) + (Rshift Q (n - Q (n - 1) + 1) : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_Icc.mp hn
        have hq1_lt : Q (n - 1) < n := by
          by_cases h3 : 3 ≤ n - 1
          · exact lt_trans (hQ.2.2.1 (n - 1) h3) (by omega)
          · have := (hQ.2.1 (n - 1) (by omega)).2; omega
        have hsub : ((n - Q (n - 1) : ℕ) : ℝ) = (n : ℝ) - (Q (n - 1) : ℝ) :=
          Nat.cast_sub (le_of_lt hq1_lt)
        simpa [hsub] using hpt_R (n - Q (n - 1)) (by omega)
      have hW_splitR : ∑ n ∈ Finset.Icc N0 (N - 1),
            ((Rshift Q (n - Q (n - 1)) : ℝ) + (Rshift Q (n - Q (n - 1) + 1) : ℝ)) ≤
          ∑ n ∈ Finset.Icc N0 N,
            ((Rshift Q (n - Q (n - 1)) : ℝ) + (Rshift Q (n - Q (n - 2)) : ℝ)) := by
        exact_mod_cast hW_split
      exact le_trans hstep hW_splitR
    have hsum_n : ∑ n ∈ Finset.Icc N0 (N - 1), (n : ℝ) =
        ((N - 1 : ℕ) : ℝ) * (((N - 1 : ℕ) : ℝ) + 1) / 2 -
        ((N0 - 1 : ℕ) : ℝ) * (((N0 - 1 : ℕ) : ℝ) + 1) / 2 := by
      have hsplit : Finset.Icc 1 (N - 1) = Finset.Icc 1 (N0 - 1) ∪ Finset.Icc N0 (N - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N0 - 1)) (Finset.Icc N0 (N - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have htot := sum_Icc_id_real (N - 1)
      rw [hsplit, Finset.sum_union hdisj, sum_Icc_id_real (N0 - 1)] at htot
      linarith
    have hsum_Q1 : ∑ n ∈ Finset.Icc N0 (N - 1), (Q (n - 1) : ℝ) ≤ (sumF Q N : ℝ) := by
      have hbij : ∑ n ∈ Finset.Icc N0 (N - 1), (Q (n - 1) : ℝ) =
          ∑ k ∈ Finset.Icc (N0 - 1) (N - 2), (Q k : ℝ) :=
        Finset.sum_bij (fun n _ => n - 1)
          (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
          (fun _ h1 _ h2 h => by (try dsimp only at h); simp only [Finset.mem_Icc] at h1 h2; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega), by (try dsimp only); omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hnat : ∑ k ∈ Finset.Icc (N0 - 1) (N - 2), Q k ≤ sumF Q N := by
        dsimp only [sumF]
        exact Finset.sum_le_sum_of_subset (fun k hk => by
          simp only [Finset.mem_Icc] at hk ⊢; omega)
      exact_mod_cast hnat
    have hW_lb2 : α * ((N : ℝ) ^ 2 / 2 - (N : ℝ) - (N0 : ℝ) ^ 2 - (sumF Q N : ℝ)) -
        ((N0 : ℝ) + 1) * (N : ℝ) ≤
        ∑ n ∈ Finset.Icc N0 N,
          ((Rshift Q (n - Q (n - 1)) : ℝ) + (Rshift Q (n - Q (n - 2)) : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_n,
          Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hW_lb
      have hcard_le : ((N - 1 + 1 - N0 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show N - 1 + 1 - N0 ≤ N by omega)
      have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
      have hN0m1 : ((N0 - 1 : ℕ) : ℝ) ≤ (N0 : ℝ) := by
        exact_mod_cast (show N0 - 1 ≤ N0 by omega)
      have hN0_geR : (3 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_ge
      have hN0m1_nn : (0 : ℝ) ≤ ((N0 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hN0sq : ((N0 - 1 : ℕ) : ℝ) * (((N0 - 1 : ℕ) : ℝ) + 1) / 2 ≤ (N0 : ℝ) ^ 2 := by
        nlinarith only [hN0m1, hN0_geR, hN0m1_nn]
      rw [hNm1] at hW_lb
      nlinarith only [hW_lb, hsum_Q1, hcard_le, hN0sq, hN0_geR, hα0]
    have hexR : 3 * (sumF Q N : ℝ) +
        ∑ n ∈ Finset.Icc N0 N,
          ((Rshift Q (n - Q (n - 1)) : ℝ) + (Rshift Q (n - Q (n - 2)) : ℝ)) ≤
        (N : ℝ) ^ 2 + 6 * (N : ℝ) + 3 * (sumF Q (N0 - 1) : ℝ) := by
      have hQN : (Q N : ℤ) ≤ (N : ℤ) := by exact_mod_cast (hQ.2.1 N (by omega)).2
      have hQN1 : (Q (N - 1) : ℤ) ≤ (N : ℤ) := by
        have h := (hQ.2.1 (N - 1) (by omega)).2; omega
      have h1 : 3 * (sumF Q N : ℤ) +
          ∑ n ∈ Finset.Icc N0 N,
            ((Rshift Q (n - Q (n - 1)) : ℤ) + (Rshift Q (n - Q (n - 2)) : ℤ)) ≤
          (N : ℤ) ^ 2 + 6 * (N : ℤ) + 3 * (sumF Q (N0 - 1) : ℤ) := by
        have hnonneg : (0 : ℤ) ≤ ((N0 - 1 : ℕ) : ℤ) * (((N0 - 1 : ℕ) : ℤ) + 3) := by positivity
        have hq1 : (0 : ℤ) ≤ (Q (N0 - 2) : ℤ) := Nat.cast_nonneg _
        have hq2 : (0 : ℤ) ≤ (Q (N0 - 1) : ℤ) := Nat.cast_nonneg _
        nlinarith only [hex, hQN, hQN1, hnonneg, hq1, hq2]
      exact_mod_cast h1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN0_nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg N0
    have hS0_nn : (0 : ℝ) ≤ (sumF Q (N0 - 1) : ℝ) := Nat.cast_nonneg _
    dsimp only [B0]
    nlinarith only [hW_lb2, hexR, hN1, hN0_nn, hS0_nn, hα0, hα1]
  refine ⟨hpair_id, henergy, ?_⟩
  intro α hα0 hα1 hlb
  have hgt32 : (3 / 2 : ℝ) < (3 - α) / (2 - α) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hmu_ge : ∀ (μ C : ℝ) (M0 : ℕ), 0 < μ →
      (∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
      (3 - α) / (2 - α) ≤ μ := by
    intro μ C M0 hμ hF
    rcases henergy α hα0 hα1 hlb with ⟨C1, hC1⟩
    rcases sumF_lower_from_occupancy_bound Q μ C M0 hμ hF with ⟨D, hD⟩
    by_contra hlt
    push_neg at hlt
    have hcoeff_pos : 0 < (3 - α) / (2 * μ) - (1 - α / 2) := by
      have h1 : μ * (2 - α) < 3 - α := (lt_div_iff₀ (by linarith)).mp hlt
      have h2 : (1 - α / 2) * (2 * μ) < 3 - α := by linarith
      rw [sub_pos, lt_div_iff₀ (by positivity)]; exact h2
    obtain ⟨N, hN⟩ := exists_nat_gt
      (max ((N0 + 2 : ℕ) : ℝ)
        ((C1 + (3 - α) * D + (3 - α) * |D| + 1) / ((3 - α) / (2 * μ) - (1 - α / 2)) + 1))
    have hNN0 : N0 + 2 ≤ N := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hN)
    have hNbig : (C1 + (3 - α) * D + (3 - α) * |D| + 1) /
        ((3 - α) / (2 * μ) - (1 - α / 2)) + 1 < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hu := hC1 N hNN0
    have hl := hD N
    have h3a : (0 : ℝ) < 3 - α := by linarith
    have hrew : (3 - α) * ((N : ℝ) ^ 2 / (2 * μ)) = ((3 - α) / (2 * μ)) * (N : ℝ) ^ 2 := by ring
    have hmul_l : ((3 - α) / (2 * μ)) * (N : ℝ) ^ 2 - (3 - α) * D * (N : ℝ) - (3 - α) * D ≤
        (3 - α) * (sumF Q N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hl h3a.le
      rw [mul_sub, mul_sub, hrew] at h1
      linarith
    have hDabs : (3 - α) * D ≤ (3 - α) * |D| * (N : ℝ) := by
      have h1 : D ≤ |D| := le_abs_self D
      have h2 : 0 ≤ |D| := abs_nonneg D
      have h3 : D ≤ |D| * (N : ℝ) := by nlinarith only [h1, h2, hN1]
      have h4 := mul_le_mul_of_nonneg_left h3 h3a.le
      linarith
    have hlin : ((3 - α) / (2 * μ) - (1 - α / 2)) * (N : ℝ) ^ 2 ≤
        (C1 + (3 - α) * D + (3 - α) * |D|) * (N : ℝ) := by
      nlinarith only [hu, hmul_l, hDabs]
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hdiv : ((3 - α) / (2 * μ) - (1 - α / 2)) * (N : ℝ) ≤ C1 + (3 - α) * D + (3 - α) * |D| := by
      nlinarith only [hlin, hNpos]
    have hcontr : C1 + (3 - α) * D + (3 - α) * |D| + 1 <
        ((3 - α) / (2 * μ) - (1 - α / 2)) * (N : ℝ) := by
      have h1 : (C1 + (3 - α) * D + (3 - α) * |D| + 1) /
          ((3 - α) / (2 * μ) - (1 - α / 2)) < (N : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hcoeff_pos).mp h1
      linarith
    linarith
  refine ⟨hmu_ge, hgt32, ?_⟩
  rintro ⟨C, M0, hF⟩
  have := hmu_ge (3 / 2) C M0 (by norm_num) hF
  linarith

/-! ### Satz 5: Exaktes Duales Packungs-Erhaltungsgesetz (`Δ_Q(2K) + Δ_{R'}(2K) = K`) & Elementare Dual-Überdispersion -/

private lemma pack_identity_any (f : ℕ → ℕ) (K : ℕ)
    (hmap : ∀ k ∈ Finset.Icc 1 (2 * K), f k ∈ Finset.Icc 1 (2 * K)) :
    packDeficit f K + packOvershoot f K =
      (sumF f (2 * K) : ℤ) - (K : ℤ) * ((K : ℤ) + 1) := by
  have hsum_c : (∑ v ∈ Finset.Icc 1 (2 * K), (multQ f (2 * K) v : ℤ)) = 2 * (K : ℤ) := by
    exact_mod_cast sum_multQ_eq_card f (2 * K) (2 * K) hmap
  have hsum_fv : (∑ v ∈ Finset.Icc 1 (2 * K), (multQ f (2 * K) v : ℤ) * (v : ℤ)) =
      (sumF f (2 * K) : ℤ) := by
    exact_mod_cast sum_multQ_mul_eq_sumF f (2 * K) (2 * K) hmap
  have hsplit : Finset.Icc 1 (2 * K) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (2 * K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (2 * K)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hshift : ∑ v ∈ Finset.Icc 1 (2 * K), (multQ f (2 * K) v : ℤ) * ((v : ℤ) - (K : ℤ)) =
      (sumF f (2 * K) : ℤ) - 2 * (K : ℤ) ^ 2 := by
    have h1 : ∑ v ∈ Finset.Icc 1 (2 * K), (multQ f (2 * K) v : ℤ) * ((v : ℤ) - (K : ℤ)) =
        (∑ v ∈ Finset.Icc 1 (2 * K), (multQ f (2 * K) v : ℤ) * (v : ℤ)) -
        (K : ℤ) * (∑ v ∈ Finset.Icc 1 (2 * K), (multQ f (2 * K) v : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hsum_fv, hsum_c]; ring
  rw [hsplit, Finset.sum_union hdisj] at hshift
  have hbase : ∑ v ∈ Finset.Icc 1 K, (2 : ℤ) * ((K : ℤ) - (v : ℤ)) = (K : ℤ) ^ 2 - (K : ℤ) := by
    have h1 : ∑ v ∈ Finset.Icc 1 K, (2 : ℤ) * ((K : ℤ) - (v : ℤ)) =
        (∑ _v ∈ Finset.Icc 1 K, 2 * (K : ℤ)) - 2 * (∑ v ∈ Finset.Icc 1 K, (v : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, sum_Icc_id_int K, Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega,
        nsmul_eq_mul]
    ring
  have hdef : packDeficit f K =
      (∑ v ∈ Finset.Icc 1 K, (2 : ℤ) * ((K : ℤ) - (v : ℤ))) +
      (∑ v ∈ Finset.Icc 1 K, (multQ f (2 * K) v : ℤ) * ((v : ℤ) - (K : ℤ))) := by
    unfold packDeficit
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold packOvershoot
  linarith

private lemma packOvershoot_nonneg (f : ℕ → ℕ) (K : ℕ) : 0 ≤ packOvershoot f K := by
  unfold packOvershoot
  refine Finset.sum_nonneg fun v hv => ?_
  rw [Finset.mem_Icc] at hv
  have hvK : (0 : ℤ) ≤ (v : ℤ) - (K : ℤ) := by omega
  exact mul_nonneg (Nat.cast_nonneg _) hvK

/-- **Satz 5 (Exaktes Duales Packungs-Erhaltungsgesetz & Elementare Dual-Überdispersion für alle `μ < 2`):**
    Für **jede** Folge `Q : ℕ → ℕ` mit `1 ≤ Q k ≤ k` (`∀ k ≥ 1`) und `R'(k) = k + 1 - Q(k)`:
    1. **Exaktes Duales Packungsgesetz (für jedes `K ≥ 1`):**
       `(packDeficit Q K + packOvershoot Q K) + (packDeficit (Rshift Q) K + packOvershoot (Rshift Q) K) = K`.
    2. **Scharfes `≤ 1`-Gesamtbudget bei simultaner `{0,1,2}`-Beschränkung (`c_Q ≤ 2` & `c_{R'} ≤ 2`):**
       `∑_{v=1}^M (2 - c_Q(v)) + ∑_{j=1}^M (2 - c_{R'}(j)) ≤ 1` für jedes `M ≥ 1` (0 Fehlwerte,
       höchstens **eine** `1` insgesamt in `Q` und `R'` zusammen!). Bei `Q(1) = Q(2) = 1` und
       `Q(k) < k` (`k ≥ 3`) verbraucht `c_{R'}(1) = 1` das gesamte Budget und erzwingt `c_Q(v) = 2`
       für alle `v ≥ 1` — sofort widerlegt für klassisches `Q` bereits bei `Q(9)=Q(10)=Q(11)=6`!
    3. **Rein elementare Dual-Überdispersions-Erzwingung (für ALLE Sub-2-Regime `μ = 2 - δ < 2`!):**
       Gilt `c_Q(v) ≤ 2` für `v ≥ M0` (und `∑_{v < M0} c_Q(N, v) ≤ C0`), so folgt für jedes `K ≥ M0`:
       `K · overdispR Q K ≥ ∑_{v=M0}^K (2 - c_Q(2K, v)) (K - v) - (C0 + 1) K`.
       Insbesondere:
       - Treten unendlich viele `v ≥ M0` mit `c_Q(v) ≤ 1` auf (selbst mit Dichte `0`!), so ist
         `overdispR Q K` **unbeschränkt** (`∀ B, ∃ K, B ≤ overdispR Q K`).
       - Bei globaler Sub-2-Dichte `∑_{v=M0}^K (2 - c_Q(4K, v)) ≥ δ K - C` (`δ > 0`) wächst
         `overdispR Q (2K)` **linear**: `(overdispR Q (2K) : ℝ) ≥ (δ / 2) K - C'`! -/
theorem satz5_exact_dual_packing_conservation_and_anti_simultaneous_underdispersion :
    -- Teil 1: Exaktes Duales Packungs-Erhaltungsgesetz
    (∀ (Q : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      ∀ K : ℕ,
        (packDeficit Q K + packOvershoot Q K) +
        (packDeficit (Rshift Q) K + packOvershoot (Rshift Q) K) = (K : ℤ)) ∧
    -- Teil 2: Scharfes ≤ 1-Gesamtbudget bei c_Q ≤ 2 & c_{R'} ≤ 2
    (∀ (Q cQ cR : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ N v, multQ Q N v ≤ cQ v) → (∀ v, cQ v ≤ 2) →
      (∀ N j, multQ (Rshift Q) N j ≤ cR j) → (∀ j, cR j ≤ 2) →
      (∀ M : ℕ, (∑ v ∈ Finset.Icc 1 M, (2 - cQ v)) + (∑ j ∈ Finset.Icc 1 M, (2 - cR j)) ≤ 1) ∧
      (Q 1 = 1 → Q 2 = 1 → (∀ k, 3 ≤ k → Q k < k) → (∀ v, 1 ≤ v → cQ v = 2))) ∧
    -- Teil 2b: Sofortige Widerlegung auf jedem klassischen Hofstadter-Präfix bis N = 11
    (∀ Q : ℕ → ℕ, Q 1 = 1 → Q 2 = 1 →
      (∀ n, 3 ≤ n → n ≤ 11 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      3 ≤ multQ Q 11 6) ∧
    -- Teil 3: Rein elementare Dual-Überdispersions-Erzwingung (unbeschränkt & linear)
    (∀ (Q : ℕ → ℕ) (M0 C0 : ℕ), 1 ≤ M0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ N v, M0 ≤ v → multQ Q N v ≤ 2) →
      (∀ N, ∑ v ∈ Finset.Ico 1 M0, multQ Q N v ≤ C0) →
      (∀ K, M0 ≤ K →
        ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) -
          ((C0 : ℤ) + 1) * (K : ℤ) ≤ (K : ℤ) * (overdispR Q K : ℤ)) ∧
      ((∀ B : ℕ, ∃ S : Finset ℕ, B ≤ S.card ∧ ∀ v ∈ S, M0 ≤ v ∧ ∀ N, multQ Q N v ≤ 1) →
        ∀ B : ℕ, ∃ K : ℕ, B ≤ overdispR Q K) ∧
      (∀ (δ C : ℝ), 0 < δ →
        (∀ K, M0 ≤ K → δ * (K : ℝ) - C ≤
          ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (4 * K) v : ℝ))) →
        ∃ C' : ℝ, ∀ K, M0 ≤ K →
          (δ / 2) * (K : ℝ) - C' ≤ (overdispR Q (2 * K) : ℝ))) := by
  have hcons : ∀ (Q : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      ∀ K : ℕ,
        (packDeficit Q K + packOvershoot Q K) +
        (packDeficit (Rshift Q) K + packOvershoot (Rshift Q) K) = (K : ℤ) := by
    intro Q hbd K
    have hmapQ : ∀ k ∈ Finset.Icc 1 (2 * K), Q k ∈ Finset.Icc 1 (2 * K) := fun k hk => by
      rw [Finset.mem_Icc] at hk ⊢; have := hbd k hk.1; omega
    have hmapR : ∀ k ∈ Finset.Icc 1 (2 * K), Rshift Q k ∈ Finset.Icc 1 (2 * K) := fun k hk => by
      rw [Finset.mem_Icc] at hk ⊢; have := hbd k hk.1; dsimp only [Rshift]; omega
    rw [pack_identity_any Q K hmapQ, pack_identity_any (Rshift Q) K hmapR]
    have hsum_add : (sumF Q (2 * K) : ℤ) + (sumF (Rshift Q) (2 * K) : ℤ) =
        2 * (K : ℤ) ^ 2 + 3 * (K : ℤ) := by
      have h1 : sumF Q (2 * K) + sumF (Rshift Q) (2 * K) =
          ∑ k ∈ Finset.Icc 1 (2 * K), (k + 1) := by
        dsimp only [sumF]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := (hbd k (Finset.mem_Icc.mp hk).1).2
        dsimp only [Rshift]; omega
      have h2 : ∑ k ∈ Finset.Icc 1 (2 * K), ((k : ℤ) + 1) = 2 * (K : ℤ) ^ 2 + 3 * (K : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show 2 * K + 1 - 1 = 2 * K by omega, nsmul_eq_mul, mul_one]
        have hid := sum_Icc_id_int (2 * K)
        have h2K : ((2 * K : ℕ) : ℤ) = 2 * (K : ℤ) := by push_cast; ring
        rw [h2K] at hid ⊢
        linarith
      have h1Z : (sumF Q (2 * K) : ℤ) + (sumF (Rshift Q) (2 * K) : ℤ) =
          ∑ k ∈ Finset.Icc 1 (2 * K), ((k : ℤ) + 1) := by exact_mod_cast h1
      linarith
    linarith
  refine ⟨hcons, ?_, ?_, ?_⟩
  · -- Teil 2: Scharfes ≤ 1-Gesamtbudget
    intro Q cQ cR hbd hQle hcQ2 hRle hcR2
    have hbud : ∀ M : ℕ, (∑ v ∈ Finset.Icc 1 M, (2 - cQ v)) + (∑ j ∈ Finset.Icc 1 M, (2 - cR j)) ≤ 1 := by
      intro M
      set K : ℕ := 2 * M + 1
      have hEq := hcons Q hbd K
      have hovQ : 0 ≤ packOvershoot Q K := packOvershoot_nonneg Q K
      have hovR : 0 ≤ packOvershoot (Rshift Q) K := packOvershoot_nonneg (Rshift Q) K
      have hdefQ_ge : ((M + 1 : ℕ) : ℤ) * ((∑ v ∈ Finset.Icc 1 M, (2 - cQ v) : ℕ) : ℤ) ≤
          packDeficit Q K := by
        have hsub : ∑ v ∈ Finset.Icc 1 M, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) ≤
            packDeficit Q K := by
          unfold packDeficit
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun v hv => by simp only [Finset.mem_Icc] at hv ⊢; omega)
            (fun v hv _ => by
              rw [Finset.mem_Icc] at hv
              have hm2 : multQ Q (2 * K) v ≤ 2 := le_trans (hQle _ v) (hcQ2 v)
              have h1 : (0 : ℤ) ≤ 2 - (multQ Q (2 * K) v : ℤ) := by omega
              have h2 : (0 : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
              exact mul_nonneg h1 h2)
        have hpt : ∑ v ∈ Finset.Icc 1 M, ((M + 1 : ℕ) : ℤ) * ((2 - cQ v : ℕ) : ℤ) ≤
            ∑ v ∈ Finset.Icc 1 M, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Finset.mem_Icc] at hv
          have h1 : multQ Q (2 * K) v ≤ cQ v := hQle _ v
          have h2 : cQ v ≤ 2 := hcQ2 v
          have h3 : ((2 - cQ v : ℕ) : ℤ) ≤ 2 - (multQ Q (2 * K) v : ℤ) := by omega
          have h4 : ((M + 1 : ℕ) : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
          nlinarith
        rw [← Finset.mul_sum] at hpt
        have hcast : ∑ v ∈ Finset.Icc 1 M, ((2 - cQ v : ℕ) : ℤ) =
            ((∑ v ∈ Finset.Icc 1 M, (2 - cQ v) : ℕ) : ℤ) := by rw [Nat.cast_sum]
        rw [hcast] at hpt
        linarith
      have hdefR_ge : ((M + 1 : ℕ) : ℤ) * ((∑ j ∈ Finset.Icc 1 M, (2 - cR j) : ℕ) : ℤ) ≤
          packDeficit (Rshift Q) K := by
        have hsub : ∑ j ∈ Finset.Icc 1 M, (2 - (multQ (Rshift Q) (2 * K) j : ℤ)) * ((K : ℤ) - (j : ℤ)) ≤
            packDeficit (Rshift Q) K := by
          unfold packDeficit
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun j hj _ => by
              rw [Finset.mem_Icc] at hj
              have hm2 : multQ (Rshift Q) (2 * K) j ≤ 2 := le_trans (hRle _ j) (hcR2 j)
              have h1 : (0 : ℤ) ≤ 2 - (multQ (Rshift Q) (2 * K) j : ℤ) := by omega
              have h2 : (0 : ℤ) ≤ (K : ℤ) - (j : ℤ) := by omega
              exact mul_nonneg h1 h2)
        have hpt : ∑ j ∈ Finset.Icc 1 M, ((M + 1 : ℕ) : ℤ) * ((2 - cR j : ℕ) : ℤ) ≤
            ∑ j ∈ Finset.Icc 1 M, (2 - (multQ (Rshift Q) (2 * K) j : ℤ)) * ((K : ℤ) - (j : ℤ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have h1 : multQ (Rshift Q) (2 * K) j ≤ cR j := hRle _ j
          have h2 : cR j ≤ 2 := hcR2 j
          have h3 : ((2 - cR j : ℕ) : ℤ) ≤ 2 - (multQ (Rshift Q) (2 * K) j : ℤ) := by omega
          have h4 : ((M + 1 : ℕ) : ℤ) ≤ (K : ℤ) - (j : ℤ) := by omega
          nlinarith
        rw [← Finset.mul_sum] at hpt
        have hcast : ∑ j ∈ Finset.Icc 1 M, ((2 - cR j : ℕ) : ℤ) =
            ((∑ j ∈ Finset.Icc 1 M, (2 - cR j) : ℕ) : ℤ) := by rw [Nat.cast_sum]
        rw [hcast] at hpt
        linarith
      set S : ℕ := (∑ v ∈ Finset.Icc 1 M, (2 - cQ v)) + (∑ j ∈ Finset.Icc 1 M, (2 - cR j))
      have hS_le : ((M + 1 : ℕ) : ℤ) * (S : ℤ) ≤ (K : ℤ) := by
        have hScast : (S : ℤ) = ((∑ v ∈ Finset.Icc 1 M, (2 - cQ v) : ℕ) : ℤ) +
            ((∑ j ∈ Finset.Icc 1 M, (2 - cR j) : ℕ) : ℤ) := by exact_mod_cast rfl
        rw [hScast]; linarith
      have hS_nat : (M + 1) * S ≤ 2 * M + 1 := by exact_mod_cast hS_le
      by_contra hgt
      have hS2 : 2 ≤ S := by omega
      have : (M + 1) * 2 ≤ (M + 1) * S := Nat.mul_le_mul_left (M + 1) hS2
      omega
    refine ⟨hbud, ?_⟩
    intro hQ1 hQ2 hlt v hv
    set M := max v 1
    set K := 2 * M + 1
    have hEq := hcons Q hbd K
    have hovQ : 0 ≤ packOvershoot Q K := packOvershoot_nonneg Q K
    have hovR : 0 ≤ packOvershoot (Rshift Q) K := packOvershoot_nonneg (Rshift Q) K
    have hR1_eq : multQ (Rshift Q) (2 * K) 1 = 1 := by
      unfold multQ
      have hfib : (Finset.Icc 1 (2 * K)).filter (fun k => Rshift Q k = 1) = {1} := by
        ext k
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        unfold Rshift
        constructor
        · rintro ⟨⟨hk1, _⟩, hRk⟩
          by_contra hne
          by_cases hk2 : k = 2
          · subst hk2; rw [hQ2] at hRk; omega
          · have := hlt k (by omega); omega
        · rintro rfl; rw [hQ1]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hfib, Finset.card_singleton]
    have hdefR_ge : (K : ℤ) - 1 ≤ packDeficit (Rshift Q) K := by
      unfold packDeficit
      have h1mem : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hterm := Finset.single_le_sum
        (f := fun j => (2 - (multQ (Rshift Q) (2 * K) j : ℤ)) * ((K : ℤ) - (j : ℤ)))
        (fun j hj => by
          rw [Finset.mem_Icc] at hj
          have hm2 : multQ (Rshift Q) (2 * K) j ≤ 2 := le_trans (hRle _ j) (hcR2 j)
          have h1 : (0 : ℤ) ≤ 2 - (multQ (Rshift Q) (2 * K) j : ℤ) := by omega
          have h2 : (0 : ℤ) ≤ (K : ℤ) - (j : ℤ) := by omega
          exact mul_nonneg h1 h2)
        h1mem
      try dsimp only at hterm
      rw [hR1_eq] at hterm; norm_num at hterm; linarith
    have hdefQ_ge : (2 - (cQ v : ℤ)) * ((K : ℤ) - (v : ℤ)) ≤ packDeficit Q K := by
      unfold packDeficit
      have hvmem : v ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hv, by omega⟩
      have hterm := Finset.single_le_sum
        (f := fun x => (2 - (multQ Q (2 * K) x : ℤ)) * ((K : ℤ) - (x : ℤ)))
        (fun x hx => by
          rw [Finset.mem_Icc] at hx
          have hm2 : multQ Q (2 * K) x ≤ 2 := le_trans (hQle _ x) (hcQ2 x)
          have h1 : (0 : ℤ) ≤ 2 - (multQ Q (2 * K) x : ℤ) := by omega
          have h2 : (0 : ℤ) ≤ (K : ℤ) - (x : ℤ) := by omega
          exact mul_nonneg h1 h2)
        hvmem
      try dsimp only at hterm
      have h1 : multQ Q (2 * K) v ≤ cQ v := hQle _ v
      have h2 : (0 : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
      nlinarith
    have hle1 : (2 - (cQ v : ℤ)) * ((K : ℤ) - (v : ℤ)) ≤ 1 := by linarith
    have hKv : (2 : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
    have hcQ_le2 : cQ v ≤ 2 := hcQ2 v
    nlinarith
  · -- Teil 2b: Klassisches Hofstadter Q(9) = Q(10) = Q(11) = 6 ⇒ multQ Q 11 6 ≥ 3
    intro Q hQ1 hQ2 hrec
    have h3 : Q 3 = 2 := by have := hrec 3 (by omega) (by omega); simp [hQ1, hQ2] at this; exact this
    have h4 : Q 4 = 3 := by have := hrec 4 (by omega) (by omega); simp [hQ2, h3] at this; exact this
    have h5 : Q 5 = 3 := by have := hrec 5 (by omega) (by omega); simp [hQ2, h3, h4] at this; exact this
    have h6 : Q 6 = 4 := by have := hrec 6 (by omega) (by omega); simp [h3, h4, h5] at this; exact this
    have h7 : Q 7 = 5 := by have := hrec 7 (by omega) (by omega); simp [h3, h4, h5, h6] at this; exact this
    have h8 : Q 8 = 5 := by have := hrec 8 (by omega) (by omega); simp [h3, h4, h6, h7] at this; exact this
    have h9 : Q 9 = 6 := by have := hrec 9 (by omega) (by omega); simp [h4, h7, h8] at this; exact this
    have h10 : Q 10 = 6 := by have := hrec 10 (by omega) (by omega); simp [h4, h5, h8, h9] at this; exact this
    have h11 : Q 11 = 6 := by have := hrec 11 (by omega) (by omega); simp [h5, h9, h10] at this; exact this
    have hsub : ({9, 10, 11} : Finset ℕ) ⊆ (Finset.Icc 1 11).filter (fun k => Q k = 6) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases hk with rfl | rfl | rfl <;> [exact ⟨by omega, h9⟩; exact ⟨by omega, h10⟩; exact ⟨by omega, h11⟩]
    have hcard : ({9, 10, 11} : Finset ℕ).card = 3 := by decide
    unfold multQ
    calc 3 = ({9, 10, 11} : Finset ℕ).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  · -- Teil 3: Rein elementare Dual-Überdispersions-Erzwingung
    intro Q M0 C0 hM0 hbd hle2 hhead
    have hcore : ∀ K, M0 ≤ K →
        ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) -
          ((C0 : ℤ) + 1) * (K : ℤ) ≤ (K : ℤ) * (overdispR Q K : ℤ) := by
      intro K hK
      have hEq := hcons Q hbd K
      have hovQ : 0 ≤ packOvershoot Q K := packOvershoot_nonneg Q K
      have hovR : 0 ≤ packOvershoot (Rshift Q) K := packOvershoot_nonneg (Rshift Q) K
      have hsplitQ : Finset.Icc 1 K = Finset.Ico 1 M0 ∪ Finset.Icc M0 K := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
      have hdisjQ : Disjoint (Finset.Ico 1 M0) (Finset.Icc M0 K) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      have hhead_ge : -((C0 : ℤ) * (K : ℤ)) ≤
          ∑ v ∈ Finset.Ico 1 M0, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) := by
        have h1 : ∑ v ∈ Finset.Ico 1 M0, (-(multQ Q (2 * K) v : ℤ)) * (K : ℤ) ≤
            ∑ v ∈ Finset.Ico 1 M0, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Finset.mem_Ico] at hv
          have hKv : (0 : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
          have hv_nn : (0 : ℤ) ≤ (v : ℤ) := Nat.cast_nonneg v
          have hm_nn : (0 : ℤ) ≤ (multQ Q (2 * K) v : ℤ) := Nat.cast_nonneg _
          nlinarith
        have h2 : ∑ v ∈ Finset.Ico 1 M0, (-(multQ Q (2 * K) v : ℤ)) * (K : ℤ) =
            -(∑ v ∈ Finset.Ico 1 M0, (multQ Q (2 * K) v : ℤ)) * (K : ℤ) := by
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        have h3 : (∑ v ∈ Finset.Ico 1 M0, (multQ Q (2 * K) v : ℤ)) ≤ (C0 : ℤ) := by
          exact_mod_cast hhead (2 * K)
        have hK_nn : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
        nlinarith
      have hdefQ_ge : ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) -
            (C0 : ℤ) * (K : ℤ) ≤ packDeficit Q K := by
        unfold packDeficit
        rw [hsplitQ, Finset.sum_union hdisjQ]
        linarith
      have hR_le : -packDeficit (Rshift Q) K ≤ (K : ℤ) * (overdispR Q K : ℤ) := by
        unfold packDeficit overdispR
        rw [← Finset.sum_neg_distrib, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hpt : -((2 - (multQ (Rshift Q) (2 * K) j : ℤ)) * ((K : ℤ) - (j : ℤ))) ≤
            ((multQ (Rshift Q) (2 * K) j - 2 : ℕ) : ℤ) * ((K : ℤ) - (j : ℤ)) := by
          by_cases h2 : 2 ≤ multQ (Rshift Q) (2 * K) j
          · have : ((multQ (Rshift Q) (2 * K) j - 2 : ℕ) : ℤ) =
                (multQ (Rshift Q) (2 * K) j : ℤ) - 2 := by omega
            rw [this]; ring_nf; exact le_rfl
          · have h0 : multQ (Rshift Q) (2 * K) j - 2 = 0 := by omega
            rw [h0]; simp only [Nat.cast_zero, zero_mul]
            have h1 : (0 : ℤ) ≤ 2 - (multQ (Rshift Q) (2 * K) j : ℤ) := by omega
            have h3 : (0 : ℤ) ≤ (K : ℤ) - (j : ℤ) := by omega
            nlinarith
        have hleK : ((multQ (Rshift Q) (2 * K) j - 2 : ℕ) : ℤ) * ((K : ℤ) - (j : ℤ)) ≤
            (K : ℤ) * ((multQ (Rshift Q) (2 * K) j - 2 : ℕ) : ℤ) := by
          have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
          have hm_nn : (0 : ℤ) ≤ ((multQ (Rshift Q) (2 * K) j - 2 : ℕ) : ℤ) := Nat.cast_nonneg _
          nlinarith
        linarith
      linarith
    refine ⟨hcore, ?_, ?_⟩
    · -- Unbeschränktheit von overdispR bei unendlich vielen v ≥ M0 mit c_Q(v) ≤ 1
      intro hinf B
      rcases hinf (2 * (B + C0 + 1)) with ⟨S, hScard, hSprop⟩
      set V : ℕ := max M0 (S.sup id)
      set K : ℕ := 2 * V
      refine ⟨K, ?_⟩
      have hcoreK := hcore K (by omega)
      have hsub : S ⊆ Finset.Icc M0 K := fun v hv => by
        rw [Finset.mem_Icc]
        have h1 := (hSprop v hv).1
        have h2 : v ≤ S.sup id := Finset.le_sup (f := id) hv
        omega
      have hsum_ge : ∑ v ∈ S, ((K : ℤ) - (v : ℤ)) ≤
          ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) := by
        have h1 : ∑ v ∈ S, ((K : ℤ) - (v : ℤ)) ≤
            ∑ v ∈ S, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have h1v := (hSprop v hv).2 (2 * K)
          have h2v : v ≤ S.sup id := Finset.le_sup (f := id) hv
          have hKv : (0 : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
          have h2m : (1 : ℤ) ≤ 2 - (multQ Q (2 * K) v : ℤ) := by omega
          nlinarith
        have h2 : ∑ v ∈ S, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) ≤
            ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ => by
            rw [Finset.mem_Icc] at hv
            have hm2 := hle2 (2 * K) v hv.1
            have h1' : (0 : ℤ) ≤ 2 - (multQ Q (2 * K) v : ℤ) := by omega
            have h2' : (0 : ℤ) ≤ (K : ℤ) - (v : ℤ) := by omega
            exact mul_nonneg h1' h2'
        linarith
      have hS_ge : (S.card : ℤ) * (V : ℤ) ≤ ∑ v ∈ S, ((K : ℤ) - (v : ℤ)) := by
        calc (S.card : ℤ) * (V : ℤ) = ∑ _v ∈ S, (V : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ S, ((K : ℤ) - (v : ℤ)) := Finset.sum_le_sum fun v hv => by
              have h2v : v ≤ S.sup id := Finset.le_sup (f := id) hv
              omega
      have hVpos : (0 : ℤ) < (V : ℤ) := by omega
      have hK_eq : (K : ℤ) = 2 * (V : ℤ) := by exact_mod_cast rfl
      have hScardZ : 2 * ((B : ℤ) + (C0 : ℤ) + 1) ≤ (S.card : ℤ) := by exact_mod_cast hScard
      have hfinal : (B : ℤ) ≤ (overdispR Q K : ℤ) := by
        nlinarith only [hcoreK, hsum_ge, hS_ge, hVpos, hK_eq, hScardZ]
      exact_mod_cast hfinal
    · -- Lineares Wachstum von overdispR Q (2*K) bei globaler Sub-2-Dichte δ > 0
      intro δ C _ hdens
      refine ⟨C / 2 + (C0 : ℝ) + 1, fun K hK => ?_⟩
      have hcore2K := hcore (2 * K) (by omega)
      have hcore2KR : ∑ v ∈ Finset.Icc M0 (2 * K),
            (2 - (multQ Q (4 * K) v : ℝ)) * (2 * (K : ℝ) - (v : ℝ)) -
            ((C0 : ℝ) + 1) * (2 * (K : ℝ)) ≤
          2 * (K : ℝ) * (overdispR Q (2 * K) : ℝ) := by
        have hR : ((∑ v ∈ Finset.Icc M0 (2 * K),
            (2 - (multQ Q (2 * (2 * K)) v : ℤ)) * (((2 * K : ℕ) : ℤ) - (v : ℤ)) -
            ((C0 : ℤ) + 1) * ((2 * K : ℕ) : ℤ) : ℤ) : ℝ) ≤
          ((((2 * K : ℕ) : ℤ) * (overdispR Q (2 * K) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcore2K
        rw [show 2 * (2 * K) = 4 * K by omega] at hR
        push_cast at hR
        exact hR
      have hsub : ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (4 * K) v : ℝ)) * (K : ℝ) ≤
          ∑ v ∈ Finset.Icc M0 (2 * K), (2 - (multQ Q (4 * K) v : ℝ)) * (2 * (K : ℝ) - (v : ℝ)) := by
        have h1 : ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (4 * K) v : ℝ)) * (K : ℝ) ≤
            ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (4 * K) v : ℝ)) * (2 * (K : ℝ) - (v : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Finset.mem_Icc] at hv
          have hm2 : (multQ Q (4 * K) v : ℝ) ≤ 2 := by exact_mod_cast hle2 (4 * K) v hv.1
          have hvK : (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast hv.2
          nlinarith only [hm2, hvK]
        have h2 : ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (4 * K) v : ℝ)) * (2 * (K : ℝ) - (v : ℝ)) ≤
            ∑ v ∈ Finset.Icc M0 (2 * K), (2 - (multQ Q (4 * K) v : ℝ)) * (2 * (K : ℝ) - (v : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun v hv => by simp only [Finset.mem_Icc] at hv ⊢; omega)
            (fun v hv _ => by
              rw [Finset.mem_Icc] at hv
              have hm2 : (multQ Q (4 * K) v : ℝ) ≤ 2 := by exact_mod_cast hle2 (4 * K) v hv.1
              have hv2K : (v : ℝ) ≤ 2 * (K : ℝ) := by
                have : (v : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast hv.2
                push_cast at this; linarith
              nlinarith only [hm2, hv2K])
        linarith
      rw [← Finset.sum_mul] at hsub
      have hdK := hdens K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      nlinarith only [hcore2KR, hsub, hdK, hKpos]

/-! ### Satz 6 (Subgoal #3 / Master-Brücke): Ganzzahlige Gap-2-Brücke & Vollständige `{1, 2}`-Unterdispersions-Synthese -/

/-- **Satz 6 (Modulare Gap-2-Master-Brücke in `Amarant.Gap2` & `{1, 2}`-Unterdispersions-Synthese):**
    1. **Ganzzahlige Gap-2-Master-Brücke (direkt auf `R3_34_scaled`):**
       Gibt es oberhalb jeder Schwelle `M0` einen Werteblock `[A, B)` (mit Abschlussindex `N`,
       sodass alle Treffer `< B` bis `N` liegen), auf dem ENTWEDER
       - **(a)** die Blockbelegung `< 1` liegt (`∑_{m ∈ [A, B)} c_Q(N, m) < B - A`), ODER
       - **(b)** das skalierte Grad-3-Zertifikat positiv ist (`0 < ∑_{m ∈ [A, B)} R3_34_scaled (c_Q(N, m))`),
       so lässt `Q(ℕ₊)` unbedingt unendlich viele positive ganze Zahlen aus!
    2. **Gesamtsynthese für globale `{1, 2}`-Unterdispersion unter linearer Untergrenze `Q(n) ≥ α n`:**
       Bleibt eine globale Hofstadter-Folge `Q` mit `Q(n) ≥ α n` (`0 < α ≤ 1`) oberhalb `M0` in
       `c_Q(m) ∈ {1, 2}` gefangen, so gilt simultan:
       - **(i)** Sie verletzt zwingend die Modul-95-Satz-11-Barriere (`μ ≥ (3 - α)/(2 - α) > 3/2`,
         keine globale Schranke `F_N(M) ≤ (3/2) M + C` ist möglich);
       - **(ii)** Tritt `c_Q(m) = 1` unendlich oft auf, so ist die Dual-Adress-Überdispersion
         `overdispR Q K` unbeschränkt (und bei globaler Sub-2-Dichte `δ > 0` linear `≥ (δ/2) K - O(1)`). -/
theorem satz6_gap2_master_bridge_and_underdispersion_dichotomy :
    -- Teil 1: Ganzzahlige Gap-2-Master-Brücke (a) μ < 1 oder (b) ∑ R3_34_scaled > 0 ⇒ ∞ Fehlwerte
    (∀ Q : ℕ → ℕ,
      (∀ M0 : ℕ, ∃ A B N : ℕ, M0 ≤ A ∧ A < B ∧
        (∀ n, 1 ≤ n → Q n < B → n ≤ N) ∧
        ((∑ m ∈ Finset.Ico A B, multQ Q N m) < B - A ∨
         0 < ∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m))) →
      ∀ M0 : ℕ, ∃ m, M0 ≤ m ∧ ∀ n, 1 ≤ n → Q n ≠ m) ∧
    -- Teil 2: Gesamtsynthese der globalen {1, 2}-Unterdispersions-Obstruktionen unter Q(n) ≥ α n
    (∀ (Q : ℕ → ℕ) (N0 M0 C0 : ℕ) (α : ℝ),
      1 ≤ M0 → 0 < α → α ≤ 1 →
      IsTailLegalHofstadter Q N0 →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
      (∀ N m, M0 ≤ m → multQ Q N m ≤ 2) →
      (∀ N, ∑ v ∈ Finset.Ico 1 M0, multQ Q N v ≤ C0) →
      (∀ (μ C : ℝ) (M1 : ℕ), 0 < μ →
        (∀ M, M1 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
        (3 - α) / (2 - α) ≤ μ) ∧
      (¬ ∃ (C : ℝ) (M1 : ℕ), ∀ M, M1 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ) + C) ∧
      ((∀ B : ℕ, ∃ S : Finset ℕ, B ≤ S.card ∧ ∀ v ∈ S, M0 ≤ v ∧ ∀ N, multQ Q N v ≤ 1) →
        ∀ B : ℕ, ∃ K : ℕ, B ≤ overdispR Q K)) := by
  constructor
  · intro Q hblocks M0
    rcases hblocks M0 with ⟨A, B, N, hMA, hAB, hfin, hcond⟩
    have hmiss : ∃ m ∈ Finset.Ico A B, multQ Q N m = 0 := by
      by_contra hnone
      push_neg at hnone
      rcases hcond with hlt1 | hr3pos
      · have hge : B - A ≤ ∑ m ∈ Finset.Ico A B, multQ Q N m := by
          calc B - A = ∑ _m ∈ Finset.Ico A B, 1 := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
            _ ≤ ∑ m ∈ Finset.Ico A B, multQ Q N m := Finset.sum_le_sum fun m hm =>
                Nat.one_le_iff_ne_zero.mpr (hnone m hm)
        omega
      · have hle0 : ∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m) ≤ 0 :=
          Finset.sum_nonpos fun m hm =>
            r3_34_nonpos_of_pos _
              (Nat.one_le_iff_ne_zero.mpr (hnone m hm))
        omega
    rcases hmiss with ⟨m, hm, hzero⟩
    rw [Finset.mem_Ico] at hm
    refine ⟨m, by omega, fun n hn hQn => ?_⟩
    have hnN : n ≤ N := hfin n hn (by omega)
    have hmem : n ∈ (Finset.Icc 1 N).filter (fun k => Q k = m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hnN⟩, hQn⟩
    have hpos : 0 < multQ Q N m := Finset.card_pos.mpr ⟨n, hmem⟩
    omega
  · intro Q N0 M0 C0 α hM0 hα0 hα1 hQ hlb hle2 hhead
    have hs4 := (satz4_linear_lower_bound_destroys_module95_satz11_barrier Q N0 hQ).2.2 α hα0 hα1 hlb
    have hs5 := (satz5_exact_dual_packing_conservation_and_anti_simultaneous_underdispersion.2.2.2
      Q M0 C0 hM0 hQ.2.1 hle2 hhead).2.1
    exact ⟨hs4.1, hs4.2.2, hs5⟩

/-- Canonical Amarant Solve entry point for Gap 2.3 (global obstructions & master bridge):
    bundles satz3 (unconditional floor), satz4 (mu > 3/2 barrier destruction),
    satz5 (exact dual packing conservation & forced linear overdispR), and satz6 (master bridge). -/
theorem solution :
    (∀ (Q : ℕ → ℕ) (N0 : ℕ), IsTailLegalHofstadter Q N0 →
      (∃ C0 : ℝ, ∀ N : ℕ, N0 ≤ N → 3 * (sumF Q N : ℝ) ≤ (N : ℝ) ^ 2 + C0 * (N : ℝ)) ∧
      (∀ (μ C : ℝ) (M0 : ℕ), 0 < μ →
        (∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
        (3 / 2 : ℝ) ≤ μ) ∧
      (∀ (γ : ℝ) (N1 : ℕ), 1 / 2 < γ → ¬ ∀ k : ℕ, N1 ≤ k → γ * (k : ℝ) ≤ (Q k : ℝ))) ∧
    (∀ (Q : ℕ → ℕ) (N0 : ℕ), IsTailLegalHofstadter Q N0 →
      (∀ k : ℕ, N0 ≤ k →
        (Rshift Q k : ℤ) + (Rshift Q (k + 1) : ℤ) =
          (Q (k + 2) : ℤ) + (Rshift Q (k + 2 - Q (k + 1)) : ℤ) +
          (Rshift Q (k + 2 - Q k) : ℤ) - 3 ∧
        (Q (k + 2) : ℤ) - 1 ≤ (Rshift Q k : ℤ) + (Rshift Q (k + 1) : ℤ)) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 →
        (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
        ∃ C : ℝ, ∀ N : ℕ, N0 + 2 ≤ N →
          (3 - α) * (sumF Q N : ℝ) ≤ (1 - α / 2) * (N : ℝ) ^ 2 + C * (N : ℝ)) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 →
        (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
        (∀ (μ C : ℝ) (M0 : ℕ), 0 < μ →
          (∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
          (3 - α) / (2 - α) ≤ μ) ∧
        (3 / 2 : ℝ) < (3 - α) / (2 - α) ∧
        (¬ ∃ (C : ℝ) (M0 : ℕ),
          ∀ M, M0 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ) + C))) ∧
    (-- Teil 1: Exaktes Duales Packungs-Erhaltungsgesetz
    (∀ (Q : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      ∀ K : ℕ,
        (packDeficit Q K + packOvershoot Q K) +
        (packDeficit (Rshift Q) K + packOvershoot (Rshift Q) K) = (K : ℤ)) ∧
    -- Teil 2: Scharfes ≤ 1-Gesamtbudget bei c_Q ≤ 2 & c_{R'} ≤ 2
    (∀ (Q cQ cR : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ N v, multQ Q N v ≤ cQ v) → (∀ v, cQ v ≤ 2) →
      (∀ N j, multQ (Rshift Q) N j ≤ cR j) → (∀ j, cR j ≤ 2) →
      (∀ M : ℕ, (∑ v ∈ Finset.Icc 1 M, (2 - cQ v)) + (∑ j ∈ Finset.Icc 1 M, (2 - cR j)) ≤ 1) ∧
      (Q 1 = 1 → Q 2 = 1 → (∀ k, 3 ≤ k → Q k < k) → (∀ v, 1 ≤ v → cQ v = 2))) ∧
    -- Teil 2b: Sofortige Widerlegung auf jedem klassischen Hofstadter-Präfix bis N = 11
    (∀ Q : ℕ → ℕ, Q 1 = 1 → Q 2 = 1 →
      (∀ n, 3 ≤ n → n ≤ 11 → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      3 ≤ multQ Q 11 6) ∧
    -- Teil 3: Rein elementare Dual-Überdispersions-Erzwingung (unbeschränkt & linear)
    (∀ (Q : ℕ → ℕ) (M0 C0 : ℕ), 1 ≤ M0 →
      (∀ k, 1 ≤ k → 1 ≤ Q k ∧ Q k ≤ k) →
      (∀ N v, M0 ≤ v → multQ Q N v ≤ 2) →
      (∀ N, ∑ v ∈ Finset.Ico 1 M0, multQ Q N v ≤ C0) →
      (∀ K, M0 ≤ K →
        ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (2 * K) v : ℤ)) * ((K : ℤ) - (v : ℤ)) -
          ((C0 : ℤ) + 1) * (K : ℤ) ≤ (K : ℤ) * (overdispR Q K : ℤ)) ∧
      ((∀ B : ℕ, ∃ S : Finset ℕ, B ≤ S.card ∧ ∀ v ∈ S, M0 ≤ v ∧ ∀ N, multQ Q N v ≤ 1) →
        ∀ B : ℕ, ∃ K : ℕ, B ≤ overdispR Q K) ∧
      (∀ (δ C : ℝ), 0 < δ →
        (∀ K, M0 ≤ K → δ * (K : ℝ) - C ≤
          ∑ v ∈ Finset.Icc M0 K, (2 - (multQ Q (4 * K) v : ℝ))) →
        ∃ C' : ℝ, ∀ K, M0 ≤ K →
          (δ / 2) * (K : ℝ) - C' ≤ (overdispR Q (2 * K) : ℝ)))) ∧
    (-- Teil 1: Ganzzahlige Gap-2-Master-Brücke (a) μ < 1 oder (b) ∑ R3_34_scaled > 0 ⇒ ∞ Fehlwerte
    (∀ Q : ℕ → ℕ,
      (∀ M0 : ℕ, ∃ A B N : ℕ, M0 ≤ A ∧ A < B ∧
        (∀ n, 1 ≤ n → Q n < B → n ≤ N) ∧
        ((∑ m ∈ Finset.Ico A B, multQ Q N m) < B - A ∨
         0 < ∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m))) →
      ∀ M0 : ℕ, ∃ m, M0 ≤ m ∧ ∀ n, 1 ≤ n → Q n ≠ m) ∧
    -- Teil 2: Gesamtsynthese der globalen {1, 2}-Unterdispersions-Obstruktionen unter Q(n) ≥ α n
    (∀ (Q : ℕ → ℕ) (N0 M0 C0 : ℕ) (α : ℝ),
      1 ≤ M0 → 0 < α → α ≤ 1 →
      IsTailLegalHofstadter Q N0 →
      (∀ k : ℕ, 1 ≤ k → α * (k : ℝ) ≤ (Q k : ℝ)) →
      (∀ N m, M0 ≤ m → multQ Q N m ≤ 2) →
      (∀ N, ∑ v ∈ Finset.Ico 1 M0, multQ Q N v ≤ C0) →
      (∀ (μ C : ℝ) (M1 : ℕ), 0 < μ →
        (∀ M, M1 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ μ * (M : ℝ) + C) →
        (3 - α) / (2 - α) ≤ μ) ∧
      (¬ ∃ (C : ℝ) (M1 : ℕ), ∀ M, M1 ≤ M → ∀ N, (cumHit Q N M : ℝ) ≤ (3 / 2 : ℝ) * (M : ℝ) + C) ∧
      ((∀ B : ℕ, ∃ S : Finset ℕ, B ≤ S.card ∧ ∀ v ∈ S, M0 ≤ v ∧ ∀ N, multQ Q N v ≤ 1) →
        ∀ B : ℕ, ∃ K : ℕ, B ≤ overdispR Q K))) :=
  ⟨fun Q N0 hQ => satz3_unconditional_global_occupancy_floor_and_liminf_half Q N0 hQ,
   fun Q N0 hQ => satz4_linear_lower_bound_destroys_module95_satz11_barrier Q N0 hQ,
   satz5_exact_dual_packing_conservation_and_anti_simultaneous_underdispersion,
   satz6_gap2_master_bridge_and_underdispersion_dichotomy⟩

end Amarant.Gap2

-- Expose the original theorem under the entry point expected by Amarant Solve.
alias AmarantSolution.solution := Amarant.Gap2.solution
