/-
  Amarant Solve — Gap 2.2 (Subgoal #2 of erdos-422-gap-2-underdispersion)
  Sharp 1-generation refutation at strictly sub-2 occupancy mu = 7/4 (Q_sub2_74):
  no constant block length L prevents c_Q(m) in {1, 2} on legal 1-generation
  Hofstadter prefixes, even with mu < 2 and negative R3_34_scaled sum.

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


private lemma sum_r3_12_block (Q : ℕ → ℕ) (A B N : ℕ) (_hAB : A ≤ B)
    (h12 : ∀ m ∈ Finset.Ico A B, multQ Q N m = 1 ∨ multQ Q N m = 2) :
    ∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m) =
      -2 * ((∑ m ∈ Finset.Ico A B, (multQ Q N m : ℤ)) - ((B - A : ℕ) : ℤ)) := by
  have hpt : ∀ m ∈ Finset.Ico A B,
      R3_34_scaled (multQ Q N m) = -2 * ((multQ Q N m : ℤ) - 1) := by
    intro m hm
    rcases h12 m hm with h1 | h2
    · rw [h1]; norm_num [R3_34_scaled]
    · rw [h2]; norm_num [R3_34_scaled]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one]

/-- Basis-Seed `Q0_adv(3k + r) = 2k + 1_{r=0}` (exakte Realisierung von Modul 95 Satz 11, `μ = 3/2`). -/
def Q0_adv (n : ℤ) : ℤ :=
  2 * (n / 3) + if n % 3 = 0 then 1 else 0

/-- Period-7-Offset `c = (-4, 3, 3, 2, 0, 5, 5)` für die exakte 1-Generationen-Fortsetzung `Q1_adv`. -/
def c1_adv (r : ℤ) : ℤ :=
  if r = 0 then -4
  else if r = 1 then 3
  else if r = 2 then 3
  else if r = 3 then 2
  else if r = 4 then 0
  else if r = 5 then 5
  else 5

/-- Exakte 1-Generationen-Hofstadter-Fortsetzung `Q1_adv(7k + r) = 4k + c1_adv(r)` (`μ = 7/4 < 2`). -/
def Q1_adv (n : ℤ) : ℤ :=
  4 * (n / 7) + c1_adv (n % 7)

/-- Endlicher legaler `ℕ → ℕ`-Präfix der Skala `K` (`L0 = 14K`, `N = 28K`). -/
def Q_sub2_74 (K n : ℕ) : ℕ :=
  if n ≤ 2 then 1
  else if n = 3 then 2
  else if n ≤ 14 * K then (Q0_adv (n : ℤ)).toNat
  else (Q1_adv (n : ℤ)).toNat

private lemma Q1_adv_recursion_all_int (n : ℤ) :
    Q1_adv n = Q0_adv (n - Q1_adv (n - 1)) + Q0_adv (n - Q1_adv (n - 2)) := by
  unfold Q1_adv Q0_adv c1_adv
  have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hmod with h | h | h | h | h | h | h <;> omega

private lemma Q_sub2_74_Q0_eq (K n : ℕ) (h4 : 4 ≤ n) (hle : n ≤ 14 * K) :
    (Q_sub2_74 K n : ℤ) = Q0_adv (n : ℤ) := by
  unfold Q_sub2_74
  have h1 : ¬ n ≤ 2 := by omega
  have h2 : n ≠ 3 := by omega
  simp only [h1, h2, hle, ↓reduceIte]
  unfold Q0_adv
  omega

private lemma Q_sub2_74_Q1_eq (K n : ℕ) (hK : 4 ≤ K) (hgt : 14 * K < n) :
    (Q_sub2_74 K n : ℤ) = Q1_adv (n : ℤ) := by
  unfold Q_sub2_74
  have h1 : ¬ n ≤ 2 := by omega
  have h2 : n ≠ 3 := by omega
  have h3 : ¬ n ≤ 14 * K := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  unfold Q1_adv c1_adv
  omega

private lemma Q1_adv_eq_iff_0 (n m : ℤ) (hm : m % 4 = 0) :
    Q1_adv n = m ↔ n = 7 * (m / 4) + 4 ∨ n = 7 * (m / 4) + 7 := by
  unfold Q1_adv c1_adv
  have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hmod with h | h | h | h | h | h | h <;> simp only [h] <;> norm_num <;> constructor <;> omega

private lemma Q1_adv_eq_iff_1 (n m : ℤ) (hm : m % 4 = 1) :
    Q1_adv n = m ↔ n = 7 * (m / 4) - 2 ∨ n = 7 * (m / 4) - 1 := by
  unfold Q1_adv c1_adv
  have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hmod with h | h | h | h | h | h | h <;> simp only [h] <;> norm_num <;> constructor <;> omega

private lemma Q1_adv_eq_iff_2 (n m : ℤ) (hm : m % 4 = 2) :
    Q1_adv n = m ↔ n = 7 * (m / 4) + 3 := by
  unfold Q1_adv c1_adv
  have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hmod with h | h | h | h | h | h | h <;> simp only [h] <;> norm_num <;> constructor <;> omega

private lemma Q1_adv_eq_iff_3 (n m : ℤ) (hm : m % 4 = 3) :
    Q1_adv n = m ↔ n = 7 * (m / 4) + 1 ∨ n = 7 * (m / 4) + 2 := by
  unfold Q1_adv c1_adv
  have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hmod with h | h | h | h | h | h | h <;> simp only [h] <;> norm_num <;> constructor <;> omega

private lemma sum_sub2_block_pattern (a L : ℕ) :
    (∑ m ∈ Finset.Ico a (a + 4 * L), (if m % 4 = 2 then (1 : ℕ) else 2)) = 7 * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : Finset.Ico a (a + 4 * (L + 1)) =
        insert (a + 4 * L + 3) (insert (a + 4 * L + 2)
          (insert (a + 4 * L + 1) (insert (a + 4 * L) (Finset.Ico a (a + 4 * L))))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hni3 : a + 4 * L + 3 ∉ insert (a + 4 * L + 2)
        (insert (a + 4 * L + 1) (insert (a + 4 * L) (Finset.Ico a (a + 4 * L)))) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hni2 : a + 4 * L + 2 ∉ insert (a + 4 * L + 1)
        (insert (a + 4 * L) (Finset.Ico a (a + 4 * L))) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hni1 : a + 4 * L + 1 ∉ insert (a + 4 * L) (Finset.Ico a (a + 4 * L)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hni0 : a + 4 * L ∉ Finset.Ico a (a + 4 * L) := by simp
    rw [hsplit, Finset.sum_insert hni3, Finset.sum_insert hni2,
        Finset.sum_insert hni1, Finset.sum_insert hni0, ih]
    have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hm with h | h | h | h <;>
      simp only [show (a + 4 * L) % 4 = a % 4 by omega,
                 show (a + 4 * L + 1) % 4 = (a + 1) % 4 by omega,
                 show (a + 4 * L + 2) % 4 = (a + 2) % 4 by omega,
                 show (a + 4 * L + 3) % 4 = (a + 3) % 4 by omega] <;>
      split_ifs <;> omega

private lemma Q_sub2_74_leg (K : ℕ) (hK : 4 ≤ K) :
    ∀ k, 3 ≤ k → k ≤ 28 * K → 1 ≤ Q_sub2_74 K k ∧ Q_sub2_74 K k < k := by
  intro k hk3 hkN
  by_cases hk3eq : k = 3
  · subst hk3eq; simp [Q_sub2_74]
  · by_cases hle : k ≤ 14 * K
    · have hq := Q_sub2_74_Q0_eq K k (by omega) hle
      dsimp only [Q0_adv] at hq
      omega
    · have hq := Q_sub2_74_Q1_eq K k hK (by omega)
      dsimp only [Q1_adv, c1_adv] at hq
      omega

private lemma Q_sub2_74_rec (K : ℕ) (hK : 4 ≤ K) :
    ∀ n, 14 * K + 3 ≤ n → n ≤ 28 * K →
      Q_sub2_74 K n =
        Q_sub2_74 K (n - Q_sub2_74 K (n - 1)) + Q_sub2_74 K (n - Q_sub2_74 K (n - 2)) := by
  intro n hn1 hn2
  have hqn := Q_sub2_74_Q1_eq K n hK (by omega)
  have hqn1 := Q_sub2_74_Q1_eq K (n - 1) hK (by omega)
  have hqn2 := Q_sub2_74_Q1_eq K (n - 2) hK (by omega)
  have ha_bounds : 4 ≤ n - Q_sub2_74 K (n - 1) ∧ n - Q_sub2_74 K (n - 1) ≤ 14 * K := by
    dsimp only [Q1_adv, c1_adv] at hqn1; omega
  have hb_bounds : 4 ≤ n - Q_sub2_74 K (n - 2) ∧ n - Q_sub2_74 K (n - 2) ≤ 14 * K := by
    dsimp only [Q1_adv, c1_adv] at hqn2; omega
  have hqa := Q_sub2_74_Q0_eq K (n - Q_sub2_74 K (n - 1)) ha_bounds.1 ha_bounds.2
  have hqb := Q_sub2_74_Q0_eq K (n - Q_sub2_74 K (n - 2)) hb_bounds.1 hb_bounds.2
  have hmain := Q1_adv_recursion_all_int (n : ℤ)
  have h1_le : Q_sub2_74 K (n - 1) ≤ n := by
    have h := (Q_sub2_74_leg K hK (n - 1) (by omega) (by omega)).2; omega
  have h2_le : Q_sub2_74 K (n - 2) ≤ n := by
    have h := (Q_sub2_74_leg K hK (n - 2) (by omega) (by omega)).2; omega
  have hsub1 : ((n - Q_sub2_74 K (n - 1) : ℕ) : ℤ) = (n : ℤ) - Q1_adv ((n : ℤ) - 1) := by
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [Int.ofNat_sub h1_le, hqn1, h2]
  have hsub2 : ((n - Q_sub2_74 K (n - 2) : ℕ) : ℤ) = (n : ℤ) - Q1_adv ((n : ℤ) - 2) := by
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [Int.ofNat_sub h2_le, hqn2, h2]
  rw [hsub1] at hqa; rw [hsub2] at hqb
  omega

private lemma Q_sub2_74_no_Q0 (K m : ℕ) (hK : 4 ≤ K) (hm1 : 10 * K ≤ m) :
    ∀ n, 1 ≤ n → n ≤ 14 * K → Q_sub2_74 K n ≠ m := by
  intro n hn1 hn2
  by_cases h3 : n ≤ 3
  · interval_cases n <;> simp [Q_sub2_74] <;> omega
  · have hq := Q_sub2_74_Q0_eq K n (by omega) hn2
    dsimp only [Q0_adv] at hq; omega

private lemma Q_sub2_74_mult_0 (K m : ℕ) (hK : 4 ≤ K)
    (hm1 : 10 * K ≤ m) (hm2 : m < 14 * K) (hr : m % 4 = 0) :
    multQ (Q_sub2_74 K) (28 * K) m = 2 := by
  set t : ℕ := m / 4
  have hfib : (Finset.Icc 1 (28 * K)).filter (fun n => Q_sub2_74 K n = m) =
      {7 * t + 4, 7 * t + 7} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hQn⟩
      have hgt : 14 * K < n := by
        by_contra hle; exact Q_sub2_74_no_Q0 K m hK hm1 n hn1 (by omega) hQn
      have hq := Q_sub2_74_Q1_eq K n hK hgt
      have hiff := Q1_adv_eq_iff_0 (n : ℤ) (m : ℤ) (by omega)
      have heq : Q1_adv (n : ℤ) = (m : ℤ) := by omega
      have := hiff.mp heq; omega
    · rintro (rfl | rfl)
      · have hq := Q_sub2_74_Q1_eq K (7 * t + 4) hK (by omega)
        have hiff := Q1_adv_eq_iff_0 ((7 * t + 4 : ℕ) : ℤ) (m : ℤ) (by omega)
        have heq := hiff.mpr (Or.inl (by omega))
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · have hq := Q_sub2_74_Q1_eq K (7 * t + 7) hK (by omega)
        have hiff := Q1_adv_eq_iff_0 ((7 * t + 7 : ℕ) : ℤ) (m : ℤ) (by omega)
        have heq := hiff.mpr (Or.inr (by omega))
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  unfold multQ; rw [hfib, Finset.card_pair (by omega)]

private lemma Q_sub2_74_mult_1 (K m : ℕ) (hK : 4 ≤ K)
    (hm1 : 10 * K ≤ m) (hm2 : m < 14 * K) (hr : m % 4 = 1) :
    multQ (Q_sub2_74 K) (28 * K) m = 2 := by
  set t : ℕ := m / 4
  have hfib : (Finset.Icc 1 (28 * K)).filter (fun n => Q_sub2_74 K n = m) =
      {7 * t - 2, 7 * t - 1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hQn⟩
      have hgt : 14 * K < n := by
        by_contra hle; exact Q_sub2_74_no_Q0 K m hK hm1 n hn1 (by omega) hQn
      have hq := Q_sub2_74_Q1_eq K n hK hgt
      have hiff := Q1_adv_eq_iff_1 (n : ℤ) (m : ℤ) (by omega)
      have heq : Q1_adv (n : ℤ) = (m : ℤ) := by omega
      have := hiff.mp heq; omega
    · rintro (rfl | rfl)
      · have hq := Q_sub2_74_Q1_eq K (7 * t - 2) hK (by omega)
        have hiff := Q1_adv_eq_iff_1 ((7 * t - 2 : ℕ) : ℤ) (m : ℤ) (by omega)
        have heq := hiff.mpr (Or.inl (by omega))
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · have hq := Q_sub2_74_Q1_eq K (7 * t - 1) hK (by omega)
        have hiff := Q1_adv_eq_iff_1 ((7 * t - 1 : ℕ) : ℤ) (m : ℤ) (by omega)
        have heq := hiff.mpr (Or.inr (by omega))
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  unfold multQ; rw [hfib, Finset.card_pair (by omega)]

private lemma Q_sub2_74_mult_2 (K m : ℕ) (hK : 4 ≤ K)
    (hm1 : 10 * K ≤ m) (hm2 : m < 14 * K) (hr : m % 4 = 2) :
    multQ (Q_sub2_74 K) (28 * K) m = 1 := by
  set t : ℕ := m / 4
  have hfib : (Finset.Icc 1 (28 * K)).filter (fun n => Q_sub2_74 K n = m) = {7 * t + 3} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hQn⟩
      have hgt : 14 * K < n := by
        by_contra hle; exact Q_sub2_74_no_Q0 K m hK hm1 n hn1 (by omega) hQn
      have hq := Q_sub2_74_Q1_eq K n hK hgt
      have hiff := Q1_adv_eq_iff_2 (n : ℤ) (m : ℤ) (by omega)
      have heq : Q1_adv (n : ℤ) = (m : ℤ) := by omega
      have := hiff.mp heq; omega
    · rintro rfl
      have hq := Q_sub2_74_Q1_eq K (7 * t + 3) hK (by omega)
      have hiff := Q1_adv_eq_iff_2 ((7 * t + 3 : ℕ) : ℤ) (m : ℤ) (by omega)
      have heq := hiff.mpr (by omega)
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  unfold multQ; rw [hfib, Finset.card_singleton]

private lemma Q_sub2_74_mult_3 (K m : ℕ) (hK : 4 ≤ K)
    (hm1 : 10 * K ≤ m) (hm2 : m < 14 * K) (hr : m % 4 = 3) :
    multQ (Q_sub2_74 K) (28 * K) m = 2 := by
  set t : ℕ := m / 4
  have hfib : (Finset.Icc 1 (28 * K)).filter (fun n => Q_sub2_74 K n = m) =
      {7 * t + 1, 7 * t + 2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hQn⟩
      have hgt : 14 * K < n := by
        by_contra hle; exact Q_sub2_74_no_Q0 K m hK hm1 n hn1 (by omega) hQn
      have hq := Q_sub2_74_Q1_eq K n hK hgt
      have hiff := Q1_adv_eq_iff_3 (n : ℤ) (m : ℤ) (by omega)
      have heq : Q1_adv (n : ℤ) = (m : ℤ) := by omega
      have := hiff.mp heq; omega
    · rintro (rfl | rfl)
      · have hq := Q_sub2_74_Q1_eq K (7 * t + 1) hK (by omega)
        have hiff := Q1_adv_eq_iff_3 ((7 * t + 1 : ℕ) : ℤ) (m : ℤ) (by omega)
        have heq := hiff.mpr (Or.inl (by omega))
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · have hq := Q_sub2_74_Q1_eq K (7 * t + 2) hK (by omega)
        have hiff := Q1_adv_eq_iff_3 ((7 * t + 2 : ℕ) : ℤ) (m : ℤ) (by omega)
        have heq := hiff.mpr (Or.inr (by omega))
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  unfold multQ; rw [hfib, Finset.card_pair (by omega)]

private lemma Q_sub2_74_mult (K : ℕ) (hK : 4 ≤ K) :
    ∀ m ∈ Finset.Ico (10 * K) (14 * K),
      multQ (Q_sub2_74 K) (28 * K) m = if m % 4 = 2 then 1 else 2 := by
  intro m hm
  rw [Finset.mem_Ico] at hm
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · rw [Q_sub2_74_mult_0 K m hK hm.1 hm.2 hr]; simp [hr]
  · rw [Q_sub2_74_mult_1 K m hK hm.1 hm.2 hr]; simp [hr]
  · rw [Q_sub2_74_mult_2 K m hK hm.1 hm.2 hr]; simp [hr]
  · rw [Q_sub2_74_mult_3 K m hK hm.1 hm.2 hr]; simp [hr]

private lemma Q_sub2_74_sc_parity (K : ℕ) (hK : 4 ≤ K) (j : ℕ)
    (hj1 : 10 * K ≤ 4 * j + 3) (_hj2 : 4 * j + 5 < 14 * K) :
    Q_sub2_74 K (7 * j + 1) = Q_sub2_74 K (7 * j + 2) ∧ Even (Q_sub2_74 K (7 * j + 3)) ∧
    Q_sub2_74 K (7 * j + 5) = Q_sub2_74 K (7 * j + 6) ∧ Even (Q_sub2_74 K (7 * j + 7)) := by
  have hv1 : Q_sub2_74 K (7 * j + 1) = 4 * j + 3 := by
    have hq := Q_sub2_74_Q1_eq K (7 * j + 1) hK (by omega)
    have hm : ((7 * j + 1 : ℕ) : ℤ) % 7 = 1 := by omega
    have hd : ((7 * j + 1 : ℕ) : ℤ) / 7 = (j : ℤ) := by omega
    dsimp only [Q1_adv, c1_adv] at hq; rw [hm, hd] at hq; norm_num at hq; omega
  have hv2 : Q_sub2_74 K (7 * j + 2) = 4 * j + 3 := by
    have hq := Q_sub2_74_Q1_eq K (7 * j + 2) hK (by omega)
    have hm : ((7 * j + 2 : ℕ) : ℤ) % 7 = 2 := by omega
    have hd : ((7 * j + 2 : ℕ) : ℤ) / 7 = (j : ℤ) := by omega
    dsimp only [Q1_adv, c1_adv] at hq; rw [hm, hd] at hq; norm_num at hq; omega
  have hv3 : Q_sub2_74 K (7 * j + 3) = 4 * j + 2 := by
    have hq := Q_sub2_74_Q1_eq K (7 * j + 3) hK (by omega)
    have hm : ((7 * j + 3 : ℕ) : ℤ) % 7 = 3 := by omega
    have hd : ((7 * j + 3 : ℕ) : ℤ) / 7 = (j : ℤ) := by omega
    dsimp only [Q1_adv, c1_adv] at hq; rw [hm, hd] at hq; norm_num at hq; omega
  have hv5 : Q_sub2_74 K (7 * j + 5) = 4 * j + 5 := by
    have hq := Q_sub2_74_Q1_eq K (7 * j + 5) hK (by omega)
    have hm : ((7 * j + 5 : ℕ) : ℤ) % 7 = 5 := by omega
    have hd : ((7 * j + 5 : ℕ) : ℤ) / 7 = (j : ℤ) := by omega
    dsimp only [Q1_adv, c1_adv] at hq; rw [hm, hd] at hq; norm_num at hq; omega
  have hv6 : Q_sub2_74 K (7 * j + 6) = 4 * j + 5 := by
    have hq := Q_sub2_74_Q1_eq K (7 * j + 6) hK (by omega)
    have hm : ((7 * j + 6 : ℕ) : ℤ) % 7 = 6 := by omega
    have hd : ((7 * j + 6 : ℕ) : ℤ) / 7 = (j : ℤ) := by omega
    dsimp only [Q1_adv, c1_adv] at hq; rw [hm, hd] at hq; norm_num at hq; omega
  have hv7 : Q_sub2_74 K (7 * j + 7) = 4 * j := by
    have hq := Q_sub2_74_Q1_eq K (7 * j + 7) hK (by omega)
    have hm : ((7 * j + 7 : ℕ) : ℤ) % 7 = 0 := by omega
    have hd : ((7 * j + 7 : ℕ) : ℤ) / 7 = (j : ℤ) + 1 := by omega
    dsimp only [Q1_adv, c1_adv] at hq; rw [hm, hd] at hq; norm_num at hq; omega
  refine ⟨by omega, ⟨2 * j + 1, by omega⟩, by omega, ⟨2 * j, by omega⟩⟩

/-- **Satz 2 (Subgoal #2 — Exakte Widerlegung einer konstanten Blocklänge `L` für 1-Generationen-Präfixe):**
    1. Über ganz `ℤ` erfüllt `(Q0_adv, Q1_adv)` exakt die Hofstadter-Rekursion
       `Q1_adv n = Q0_adv (n - Q1_adv (n - 1)) + Q0_adv (n - Q1_adv (n - 2))` für **alle** `n : ℤ`.
    2. Für **jedes** `K ≥ 4` liefert `Q = Q_sub2_74 K` auf `ℕ` einen streng legalen Präfix bis
       `N = 28 K` (`Q 1 = Q 2 = 1`, `1 ≤ Q k < k` für alle `3 ≤ k ≤ N`), der auf der gesamten
       Generation `[14K + 3 .. 28K]` exakt `Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))` erfüllt
       und auf dem beliebig langen Werteblock `[10K, 14K)` (Länge `4K`):
       - **jedes `m ∈ [10K, 14K)`** exakt die Multiplizität `1` (`m % 4 = 2`) bzw. `2` (`m % 4 ≠ 2`) hat
         (`c_Q(m) ∈ {1, 2}` lückenlos ohne Fehlwerte!),
       - exakt **sub-2-Belegung `μ = 7/4 < 2`** (`∑ c_Q = 7 K`) erreicht,
       - exakt **negatives Grad-3-Zertifikat `∑ R3_34_scaled (c_Q m) = -6 K < 0`** erzwingt,
       - sowie exakte Selbstkollisions-Parität (`2/7`-Dichte) im Block saturiert!
    Konsequenz: Keine bloße 1-Generationen-Analyse (selbst mit Parität und `μ < 2`) kann `{1, 2}`-Unterdispersion
    auf langen Blöcken ausschließen; mehrstufige / globale Kopplung ist notwendig. -/
theorem satz2_sub2_74_underdispersion_adversary_refutes_1gen_constant_L :
    (∀ n : ℤ, Q1_adv n = Q0_adv (n - Q1_adv (n - 1)) + Q0_adv (n - Q1_adv (n - 2))) ∧
    (∀ K : ℕ, 4 ≤ K →
      let Q := Q_sub2_74 K
      let L0 := 14 * K
      let N := 28 * K
      let A := 10 * K
      let B := 14 * K
      Q 1 = 1 ∧ Q 2 = 1 ∧
      (∀ k, 3 ≤ k → k ≤ N → 1 ≤ Q k ∧ Q k < k) ∧
      (∀ n, L0 + 3 ≤ n → n ≤ N → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) ∧
      (∀ m ∈ Finset.Ico A B, multQ Q N m = if m % 4 = 2 then 1 else 2) ∧
      (∑ m ∈ Finset.Ico A B, multQ Q N m) = 7 * K ∧
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) = -6 * (K : ℤ) ∧
      (∀ j : ℕ, A ≤ 4 * j + 3 → 4 * j + 5 < B →
        Q (7 * j + 1) = Q (7 * j + 2) ∧ Even (Q (7 * j + 3)) ∧
        Q (7 * j + 5) = Q (7 * j + 6) ∧ Even (Q (7 * j + 7)))) := by
  refine ⟨Q1_adv_recursion_all_int, ?_⟩
  intro K hK Q L0 N A B
  have hQ1 : Q 1 = 1 := by simp [Q, Q_sub2_74]
  have hQ2 : Q 2 = 1 := by simp [Q, Q_sub2_74]
  have hmult := Q_sub2_74_mult K hK
  have hsum_c : (∑ m ∈ Finset.Ico A B, multQ Q N m) = 7 * K := by
    rw [Finset.sum_congr rfl hmult]
    simpa [A, B, show 10 * K + 4 * K = 14 * K by omega] using sum_sub2_block_pattern (10 * K) K
  have hsum_r3 : (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) = -6 * (K : ℤ) := by
    have h12 : ∀ m ∈ Finset.Ico A B, multQ Q N m = 1 ∨ multQ Q N m = 2 := fun m hm => by
      rw [hmult m hm]; split_ifs <;> simp
    have hid := sum_r3_12_block Q A B N (by omega) h12
    have hsumZ : (∑ m ∈ Finset.Ico A B, (multQ Q N m : ℤ)) = 7 * (K : ℤ) := by
      exact_mod_cast hsum_c
    have hBA : ((B - A : ℕ) : ℤ) = 4 * (K : ℤ) := by
      have : B - A = 4 * K := by omega
      exact_mod_cast this
    rw [hid, hsumZ, hBA]; ring
  exact ⟨hQ1, hQ2, Q_sub2_74_leg K hK, Q_sub2_74_rec K hK, hmult, hsum_c, hsum_r3,
    fun j hj1 hj2 => Q_sub2_74_sc_parity K hK j hj1 hj2⟩

/-- Canonical Amarant Solve entry point for Gap 2.2 (Subgoal #2 disproof of constant 1-gen L). -/
theorem solution :
    (∀ n : ℤ, Q1_adv n = Q0_adv (n - Q1_adv (n - 1)) + Q0_adv (n - Q1_adv (n - 2))) ∧
    (∀ K : ℕ, 4 ≤ K →
      let Q := Q_sub2_74 K
      let L0 := 14 * K
      let N := 28 * K
      let A := 10 * K
      let B := 14 * K
      Q 1 = 1 ∧ Q 2 = 1 ∧
      (∀ k, 3 ≤ k → k ≤ N → 1 ≤ Q k ∧ Q k < k) ∧
      (∀ n, L0 + 3 ≤ n → n ≤ N → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) ∧
      (∀ m ∈ Finset.Ico A B, multQ Q N m = if m % 4 = 2 then 1 else 2) ∧
      (∑ m ∈ Finset.Ico A B, multQ Q N m) = 7 * K ∧
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) = -6 * (K : ℤ) ∧
      (∀ j : ℕ, A ≤ 4 * j + 3 → 4 * j + 5 < B →
        Q (7 * j + 1) = Q (7 * j + 2) ∧ Even (Q (7 * j + 3)) ∧
        Q (7 * j + 5) = Q (7 * j + 6) ∧ Even (Q (7 * j + 7)))) :=
  satz2_sub2_74_underdispersion_adversary_refutes_1gen_constant_L

/-- Explicit disproof alias for Amarant Solve static convention. -/
theorem disproof :
    (∀ n : ℤ, Q1_adv n = Q0_adv (n - Q1_adv (n - 1)) + Q0_adv (n - Q1_adv (n - 2))) ∧
    (∀ K : ℕ, 4 ≤ K →
      let Q := Q_sub2_74 K
      let L0 := 14 * K
      let N := 28 * K
      let A := 10 * K
      let B := 14 * K
      Q 1 = 1 ∧ Q 2 = 1 ∧
      (∀ k, 3 ≤ k → k ≤ N → 1 ≤ Q k ∧ Q k < k) ∧
      (∀ n, L0 + 3 ≤ n → n ≤ N → Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) ∧
      (∀ m ∈ Finset.Ico A B, multQ Q N m = if m % 4 = 2 then 1 else 2) ∧
      (∑ m ∈ Finset.Ico A B, multQ Q N m) = 7 * K ∧
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) = -6 * (K : ℤ) ∧
      (∀ j : ℕ, A ≤ 4 * j + 3 → 4 * j + 5 < B →
        Q (7 * j + 1) = Q (7 * j + 2) ∧ Even (Q (7 * j + 3)) ∧
        Q (7 * j + 5) = Q (7 * j + 6) ∧ Even (Q (7 * j + 7)))) :=
  satz2_sub2_74_underdispersion_adversary_refutes_1gen_constant_L

end Amarant.Gap2

-- Expose the original theorem under the entry point expected by Amarant Solve.
alias AmarantSolution.solution := Amarant.Gap2.solution
