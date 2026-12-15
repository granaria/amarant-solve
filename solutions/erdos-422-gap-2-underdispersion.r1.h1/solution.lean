/-
  Amarant Solve — Gap 2.1 (Subgoal #1 of erdos-422-gap-2-underdispersion)
  Exact finite-block {1, 2}-underdispersion laws, self-collision injectivity,
  and parity ceiling for R3_34_scaled.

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


/-- Selbstkollisions-Quellmenge in `[A, B)`: `n ∈ [3..N]` mit `Q(n-1) = Q(n-2) ∈ [A, B)`. -/
def selfCollSrc (Q : ℕ → ℕ) (A B N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 N).filter (fun n => Q (n - 1) = Q (n - 2) ∧ Q (n - 1) ∈ Finset.Ico A B)

/-- Selbstkollisions-Zielmenge in `[A, B)`: `n ∈ [3..N]` mit `Q(n-1) = Q(n-2)` und `Q(n) ∈ [A, B)`. -/
def selfCollDst (Q : ℕ → ℕ) (A B N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 N).filter (fun n => Q (n - 1) = Q (n - 2) ∧ Q n ∈ Finset.Ico A B)


private lemma card_filter_even_Ico (A L : ℕ) :
    2 * ((Finset.Ico A (A + L)).filter Even).card ≤ L + 1 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    match L with
    | 0 => simp
    | 1 =>
      have hsub : ((Finset.Ico A (A + 1)).filter Even).card ≤ (Finset.Ico A (A + 1)).card :=
        Finset.card_filter_le _ _
      simp only [Nat.card_Ico, show A + 1 - A = 1 by omega] at hsub
      omega
    | L' + 2 =>
      have hsplit : Finset.Ico A (A + (L' + 2)) =
          insert (A + L' + 1) (insert (A + L') (Finset.Ico A (A + L'))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hstep : ((Finset.Ico A (A + (L' + 2))).filter Even).card =
          ((Finset.Ico A (A + L')).filter Even).card + 1 := by
        rw [hsplit, Finset.filter_insert, Finset.filter_insert]
        have hnot1 : A + L' ∉ (Finset.Ico A (A + L')).filter Even := by simp
        have hnot2 : A + L' + 1 ∉ (Finset.Ico A (A + L')).filter Even := by simp
        by_cases hp : Even (A + L')
        · have hp1 : ¬ Even (A + L' + 1) := by
            rcases hp with ⟨k, hk⟩; intro ⟨j, hj⟩; omega
          simp [hp, hp1, hnot1]
        · have hp1 : Even (A + L' + 1) := by
            rw [Nat.even_iff] at hp ⊢; omega
          simp [hp, hp1, hnot2]
      have hih := ih L' (by omega)
      omega

/-- **Satz 1 (Subgoal #1 — Exakte Finite-Block-Folgen von `c_Q(m) ∈ {1, 2}`):**
    1. Punktweise Gültigkeit des skalierten Grad-3-Zertifikats `R3_34_scaled` in `ℤ`
       (`0 ↦ 12`, `1 ↦ 0`, `2 ↦ -2`, `3 ↦ 0`, `4 ↦ 0`, `c ≥ 1 → ≤ 0`).
    2. Exakte `{1, 2}`-Blockidentität: `∑ R3_34_scaled (c_Q m) = -2 · #{c_Q = 2} = -2 · (∑ c_Q - (B - A))`.
    3. Exakte Selbstkollisions-Injektivität & Verbot aufeinanderfolgender Selbstkollisionen auf jedem
       Block `[A, B)` mit `c_Q ≤ 2`: `n ↦ Q(n-1)` bildet `selfCollSrc` injektiv in `{c_Q = 2}` ab;
       insbesondere `2 * |selfCollSrc| ≤ - ∑ R3_34_scaled (c_Q m)` auf jedem `{1, 2}`-Block!
    4. Exakte Paritätsdecke für landende Selbstkollisionen (`Even (Q n)`, `|selfCollDst| ≤ B - A + 1`)
       sowie Fehlwert-Halbierungs-Ausschluss auf `[2A', 2B')`. -/
theorem satz1_r3_34_scaled_and_finite_block_underdispersion_laws :
    -- Teil 1: Punktweise Zertifikatseigenschaften
    (R3_34_scaled 0 = 12 ∧ R3_34_scaled 1 = 0 ∧ R3_34_scaled 2 = -2 ∧
     R3_34_scaled 3 = 0 ∧ R3_34_scaled 4 = 0 ∧
     (∀ c : ℕ, 1 ≤ c → R3_34_scaled c ≤ 0) ∧
     (∀ c : ℕ, R3_34_scaled c ≤ if c = 0 then 12 else 0)) ∧
    -- Teil 2: Exakte {1, 2}-Blockidentität
    (∀ (Q : ℕ → ℕ) (A B N : ℕ), A ≤ B →
      (∀ m ∈ Finset.Ico A B, multQ Q N m = 1 ∨ multQ Q N m = 2) →
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) =
        -2 * (((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card : ℤ) ∧
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) =
        -2 * ((∑ m ∈ Finset.Ico A B, (multQ Q N m : ℤ)) - ((B - A : ℕ) : ℤ))) ∧
    -- Teil 3: Keine aufeinanderfolgenden Selbstkollisionen, Injektivität & Zertifikatskopplung
    (∀ (Q : ℕ → ℕ) (A B N : ℕ),
      (∀ m ∈ Finset.Ico A B, multQ Q N m ≤ 2) →
      (∀ n ∈ selfCollSrc Q A B N, n + 1 ∉ selfCollSrc Q A B N) ∧
      Set.InjOn (fun n => Q (n - 1)) (selfCollSrc Q A B N : Set ℕ) ∧
      (selfCollSrc Q A B N).card ≤ ((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card ∧
      (A ≤ B → (∀ m ∈ Finset.Ico A B, 1 ≤ multQ Q N m) →
        2 * ((selfCollSrc Q A B N).card : ℤ) ≤ -(∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)))) ∧
    -- Teil 4: Paritätsdecke & Fehlwert-Halbierungs-Ausschluss für landende Selbstkollisionen
    (∀ (Q : ℕ → ℕ) (A B N : ℕ),
      (∀ n, 3 ≤ n → n ≤ N → Q (n - 1) < n ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m ∈ Finset.Ico A B, multQ Q N m ≤ 2) →
      (∀ n ∈ selfCollDst Q A B N, Even (Q n)) ∧
      (selfCollDst Q A B N).card ≤ ∑ m ∈ (Finset.Ico A B).filter Even, multQ Q N m ∧
      (selfCollDst Q A B N).card ≤ B - A + 1) ∧
    (∀ (Q : ℕ → ℕ) (A' B' N : ℕ),
      (∀ n, 3 ≤ n → n ≤ N → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m ∈ Finset.Ico (2 * A') (2 * B'), multQ Q N m ≤ 2) →
      (selfCollDst Q (2 * A') (2 * B') N).card ≤
        2 * ((Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k)).card) := by
  have hpt_le0 : ∀ c : ℕ, 1 ≤ c → R3_34_scaled c ≤ 0 := by
    intro c hc
    unfold R3_34_scaled
    by_cases hle3 : c ≤ 3
    · interval_cases c <;> decide
    · have h1 : (0 : ℤ) ≤ (c : ℤ) - 1 := by omega
      have h3 : (0 : ℤ) ≤ (c : ℤ) - 3 := by omega
      have h4 : (0 : ℤ) ≤ (c : ℤ) - 4 := by omega
      have hp : (0 : ℤ) ≤ ((c : ℤ) - 1) * ((c : ℤ) - 3) * ((c : ℤ) - 4) := by positivity
      linarith
  have h12_id : ∀ (Q : ℕ → ℕ) (A B N : ℕ), A ≤ B →
      (∀ m ∈ Finset.Ico A B, multQ Q N m = 1 ∨ multQ Q N m = 2) →
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) =
        -2 * (((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card : ℤ) ∧
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) =
        -2 * ((∑ m ∈ Finset.Ico A B, (multQ Q N m : ℤ)) - ((B - A : ℕ) : ℤ)) := by
    intro Q A B N _ h12
    have hpt1 : ∀ m ∈ Finset.Ico A B,
        R3_34_scaled (multQ Q N m) = if multQ Q N m = 2 then (-2 : ℤ) else 0 := by
      intro m hm
      rcases h12 m hm with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
    have hpt2 : ∀ m ∈ Finset.Ico A B,
        R3_34_scaled (multQ Q N m) = -2 * ((multQ Q N m : ℤ) - 1) := by
      intro m hm
      rcases h12 m hm with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
    constructor
    · rw [Finset.sum_congr rfl hpt1, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          add_zero, nsmul_eq_mul]
      ring
    · rw [Finset.sum_congr rfl hpt2, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, hpt_le0, ?_⟩, h12_id, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = 0
    · subst hc; decide
    · simp only [hc, ite_false]
      exact hpt_le0 c (by omega)
  · -- Teil 3: Selbstkollisions-Injektivität & Verbot aufeinanderfolgender Selbstkollisionen
    intro Q A B N hle2
    have hno_consec : ∀ n ∈ selfCollSrc Q A B N, n + 1 ∉ selfCollSrc Q A B N := by
      intro n hn hn1
      simp only [selfCollSrc, Finset.mem_filter, Finset.mem_Icc] at hn hn1
      have hm : Q (n - 1) ∈ Finset.Ico A B := hn.2.2
      have heq1 : Q (n - 2) = Q (n - 1) := hn.2.1.symm
      have heq2 : Q n = Q (n - 1) := by
        have h := hn1.2.1
        rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at h
        exact h
      have hsub : ({n - 2, n - 1, n} : Finset ℕ) ⊆
          (Finset.Icc 1 N).filter (fun k => Q k = Q (n - 1)) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rcases hk with rfl | rfl | rfl
        · exact ⟨⟨by omega, by omega⟩, heq1⟩
        · exact ⟨⟨by omega, by omega⟩, rfl⟩
        · exact ⟨⟨by omega, by omega⟩, heq2⟩
      have hcard3 : ({n - 2, n - 1, n} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp <;> omega
      have hle := hle2 (Q (n - 1)) hm
      unfold multQ at hle
      have hsub_le := Finset.card_le_card hsub
      omega
    have hinj : Set.InjOn (fun n => Q (n - 1)) (selfCollSrc Q A B N : Set ℕ) := by
      intro n1 hn1 n2 hn2 hEq
      by_contra hne
      have hsym : ∀ a b : ℕ, a ∈ selfCollSrc Q A B N → b ∈ selfCollSrc Q A B N →
          a < b → Q (a - 1) = Q (b - 1) → False := by
        intro a b ha hb hlt hab
        simp only [selfCollSrc, Finset.mem_filter, Finset.mem_Icc] at ha hb
        have hsub : ({a - 2, a - 1, b - 1} : Finset ℕ) ⊆
            (Finset.Icc 1 N).filter (fun k => Q k = Q (a - 1)) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_Icc]
          rcases hk with rfl | rfl | rfl
          · exact ⟨⟨by omega, by omega⟩, ha.2.1.symm⟩
          · exact ⟨⟨by omega, by omega⟩, rfl⟩
          · exact ⟨⟨by omega, by omega⟩, hab.symm⟩
        have hcard3 : ({a - 2, a - 1, b - 1} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp <;> omega
        have hle := hle2 (Q (a - 1)) ha.2.2
        unfold multQ at hle
        have hsub_le := Finset.card_le_card hsub
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsym n1 n2 (Finset.mem_coe.mp hn1) (Finset.mem_coe.mp hn2) hlt hEq
      · exact hsym n2 n1 (Finset.mem_coe.mp hn2) (Finset.mem_coe.mp hn1) hgt hEq.symm
    have hmaps : ∀ n ∈ selfCollSrc Q A B N,
        Q (n - 1) ∈ (Finset.Ico A B).filter (fun m => multQ Q N m = 2) := by
      intro n hn
      simp only [selfCollSrc, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter]
      refine ⟨hn.2.2, ?_⟩
      have hle := hle2 (Q (n - 1)) hn.2.2
      have hsub : ({n - 2, n - 1} : Finset ℕ) ⊆
          (Finset.Icc 1 N).filter (fun k => Q k = Q (n - 1)) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rcases hk with rfl | rfl
        · exact ⟨⟨by omega, by omega⟩, hn.2.1.symm⟩
        · exact ⟨⟨by omega, by omega⟩, rfl⟩
      have hcard2 : ({n - 2, n - 1} : Finset ℕ).card = 2 := by
        rw [Finset.card_pair]; omega
      have hge2 : 2 ≤ multQ Q N (Q (n - 1)) := by
        unfold multQ
        calc 2 = ({n - 2, n - 1} : Finset ℕ).card := hcard2.symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    have hcard_le : (selfCollSrc Q A B N).card ≤
        ((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card := by
      calc (selfCollSrc Q A B N).card
          = ((selfCollSrc Q A B N).image (fun n => Q (n - 1))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    refine ⟨hno_consec, hinj, hcard_le, ?_⟩
    intro hAB hge1
    have h12 : ∀ m ∈ Finset.Ico A B, multQ Q N m = 1 ∨ multQ Q N m = 2 := fun m hm => by
      have h1 := hge1 m hm; have h2 := hle2 m hm; omega
    have hid := (h12_id Q A B N hAB h12).1
    have hcardZ : ((selfCollSrc Q A B N).card : ℤ) ≤
        (((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card : ℤ) := by
      exact_mod_cast hcard_le
    linarith
  · -- Teil 4a: Paritätsdecke auf landenden Selbstkollisionen
    intro Q A B N hrec hle2
    have heven : ∀ n ∈ selfCollDst Q A B N, Even (Q n) := by
      intro n hn
      simp only [selfCollDst, Finset.mem_filter, Finset.mem_Icc] at hn
      have ⟨_, _, hr⟩ := hrec n hn.1.1 hn.1.2
      rw [hr, hn.2.1]
      exact ⟨Q (n - Q (n - 2)), rfl⟩
    have hfib : (selfCollDst Q A B N).card ≤
        ∑ m ∈ (Finset.Ico A B).filter Even, multQ Q N m := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := selfCollDst Q A B N) (t := (Finset.Ico A B).filter Even) (f := Q)
        (fun n hn => by
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2.2,
                 heven n (Finset.mem_coe.mp hn)⟩)
      rw [hpart]
      refine Finset.sum_le_sum fun m _ => ?_
      unfold multQ
      refine Finset.card_le_card fun n hn => ?_
      simp only [selfCollDst, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
    have hsum_le : ∑ m ∈ (Finset.Ico A B).filter Even, multQ Q N m ≤
        2 * ((Finset.Ico A B).filter Even).card := by
      calc ∑ m ∈ (Finset.Ico A B).filter Even, multQ Q N m
          ≤ ∑ _m ∈ (Finset.Ico A B).filter Even, 2 :=
            Finset.sum_le_sum fun m hm => hle2 m (Finset.mem_filter.mp hm).1
        _ = 2 * ((Finset.Ico A B).filter Even).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have heven_card : 2 * ((Finset.Ico A B).filter Even).card ≤ B - A + 1 := by
      by_cases hAB : A ≤ B
      · simpa [show A + (B - A) = B by omega] using card_filter_even_Ico A (B - A)
      · have hemp : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hemp]
    exact ⟨heven, hfib, le_trans hfib (le_trans hsum_le heven_card)⟩
  · -- Teil 4b: Fehlwert-Halbierungs-Ausschluss auf [2A', 2B')
    intro Q A' B' N hrec hle2
    have hmap : ∀ n ∈ selfCollDst Q (2 * A') (2 * B') N,
        Q n / 2 ∈ (Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k) := by
      intro n hn
      simp only [selfCollDst, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hn
      have ⟨h1, h2, _, _, hr⟩ := hrec n hn.1.1 hn.1.2
      have hQn : Q n = 2 * Q (n - Q (n - 1)) := by
        rw [hr, hn.2.1]; ring
      have hdiv : Q n / 2 = Q (n - Q (n - 1)) := by omega
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨by omega, ?_⟩
      rw [hdiv]
      unfold multQ
      exact Finset.card_pos.mpr ⟨n - Q (n - 1),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := selfCollDst Q (2 * A') (2 * B') N)
      (t := (Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k))
      (f := fun n => Q n / 2)
      (fun n hn => hmap n (Finset.mem_coe.mp hn))
    rw [hpart]
    calc ∑ k ∈ (Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k),
            ((selfCollDst Q (2 * A') (2 * B') N).filter (fun n => Q n / 2 = k)).card
        ≤ ∑ _k ∈ (Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k), 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkIco : k ∈ Finset.Ico A' B' := (Finset.mem_filter.mp hk).1
          have h2k : 2 * k ∈ Finset.Ico (2 * A') (2 * B') := by
            rw [Finset.mem_Ico] at hkIco ⊢; omega
          have hsub : (selfCollDst Q (2 * A') (2 * B') N).filter (fun n => Q n / 2 = k) ⊆
              (Finset.Icc 1 N).filter (fun n => Q n = 2 * k) := by
            intro n hn
            simp only [selfCollDst, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            have ⟨_, _, _, _, hr⟩ := hrec n hn.1.1.1 hn.1.1.2
            have hQn : Q n = 2 * Q (n - Q (n - 1)) := by rw [hr, hn.1.2.1]; ring
            exact ⟨⟨by omega, hn.1.1.2⟩, by omega⟩
          exact le_trans (Finset.card_le_card hsub) (hle2 (2 * k) h2k)
      _ = 2 * ((Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Canonical Amarant Solve entry point for Gap 2.1 (Subgoal #1). -/
theorem solution :
    -- Teil 1: Punktweise Zertifikatseigenschaften
    (R3_34_scaled 0 = 12 ∧ R3_34_scaled 1 = 0 ∧ R3_34_scaled 2 = -2 ∧
     R3_34_scaled 3 = 0 ∧ R3_34_scaled 4 = 0 ∧
     (∀ c : ℕ, 1 ≤ c → R3_34_scaled c ≤ 0) ∧
     (∀ c : ℕ, R3_34_scaled c ≤ if c = 0 then 12 else 0)) ∧
    -- Teil 2: Exakte {1, 2}-Blockidentität
    (∀ (Q : ℕ → ℕ) (A B N : ℕ), A ≤ B →
      (∀ m ∈ Finset.Ico A B, multQ Q N m = 1 ∨ multQ Q N m = 2) →
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) =
        -2 * (((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card : ℤ) ∧
      (∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)) =
        -2 * ((∑ m ∈ Finset.Ico A B, (multQ Q N m : ℤ)) - ((B - A : ℕ) : ℤ))) ∧
    -- Teil 3: Keine aufeinanderfolgenden Selbstkollisionen, Injektivität & Zertifikatskopplung
    (∀ (Q : ℕ → ℕ) (A B N : ℕ),
      (∀ m ∈ Finset.Ico A B, multQ Q N m ≤ 2) →
      (∀ n ∈ selfCollSrc Q A B N, n + 1 ∉ selfCollSrc Q A B N) ∧
      Set.InjOn (fun n => Q (n - 1)) (selfCollSrc Q A B N : Set ℕ) ∧
      (selfCollSrc Q A B N).card ≤ ((Finset.Ico A B).filter (fun m => multQ Q N m = 2)).card ∧
      (A ≤ B → (∀ m ∈ Finset.Ico A B, 1 ≤ multQ Q N m) →
        2 * ((selfCollSrc Q A B N).card : ℤ) ≤ -(∑ m ∈ Finset.Ico A B, R3_34_scaled (multQ Q N m)))) ∧
    -- Teil 4: Paritätsdecke & Fehlwert-Halbierungs-Ausschluss für landende Selbstkollisionen
    (∀ (Q : ℕ → ℕ) (A B N : ℕ),
      (∀ n, 3 ≤ n → n ≤ N → Q (n - 1) < n ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m ∈ Finset.Ico A B, multQ Q N m ≤ 2) →
      (∀ n ∈ selfCollDst Q A B N, Even (Q n)) ∧
      (selfCollDst Q A B N).card ≤ ∑ m ∈ (Finset.Ico A B).filter Even, multQ Q N m ∧
      (selfCollDst Q A B N).card ≤ B - A + 1) ∧
    (∀ (Q : ℕ → ℕ) (A' B' N : ℕ),
      (∀ n, 3 ≤ n → n ≤ N → 1 ≤ Q (n - 1) ∧ Q (n - 1) < n ∧ 1 ≤ Q (n - 2) ∧ Q (n - 2) < n ∧
        Q n = Q (n - Q (n - 1)) + Q (n - Q (n - 2))) →
      (∀ m ∈ Finset.Ico (2 * A') (2 * B'), multQ Q N m ≤ 2) →
      (selfCollDst Q (2 * A') (2 * B') N).card ≤
        2 * ((Finset.Ico A' B').filter (fun k => 1 ≤ multQ Q N k)).card) :=
  satz1_r3_34_scaled_and_finite_block_underdispersion_laws

end Amarant.Gap2

-- Expose the original theorem under the entry point expected by Amarant Solve.
alias AmarantSolution.solution := Amarant.Gap2.solution
