import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7440_aux

open PEqualNP.UniformTemplate

theorem iter_add (n r m : Nat) (rules : List Rule) (a : Nat) : ∀ (b : Nat) (s : List Nat),
    iter n r m rules (a + b) s = iter n r m rules a (iter n r m rules b s)
  | 0, _ => rfl
  | b + 1, s => by
    have h := iter_add n r m rules a b (round n r m rules s)
    show iter n r m rules (a + b) (round n r m rules s) = iter n r m rules a (iter n r m rules b (round n r m rules s))
    exact h

theorem iter_fix (n r m : Nat) (rules : List Rule) (s : List Nat) (h : round n r m rules s = s) :
    ∀ k, iter n r m rules k s = s
  | 0 => rfl
  | k + 1 => by
    show iter n r m rules k (round n r m rules s) = s
    rw [h]
    exact iter_fix n r m rules s h k

def fastOK (n r m : Nat) (rules : List Rule) (K : Nat) : Bool :=
  decide (K ≤ rules.length * n ^ r) &&
    (round n r m rules (iter n r m rules K (rules.map fun _ => 0)) == iter n r m rules K (rules.map fun _ => 0)) &&
    ((getRel (iter n r m rules K (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) == threeCol n m)

theorem fastOK_sound (n r m : Nat) (rules : List Rule) (K : Nat) (h : fastOK n r m rules K = true) :
    (answer n r m rules == threeCol n m) = true := by
  unfold fastOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hK, hfix⟩, hans⟩ := h
  have hfix' := beq_iff_eq.mp hfix
  show ((getRel (iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length
    == 2 ^ (n ^ r) - 1) == threeCol n m) = true
  have e : rules.length * n ^ r = (rules.length * n ^ r - K) + K := by omega
  rw [e, iter_add, iter_fix _ _ _ _ _ hfix']
  exact hans

theorem rightTo_of (N r K : Nat) (rules : List Rule)
    (h : ∀ k, k < N → ∀ m, m < 2 ^ ((k + 1) * ((k + 1) - 1) / 2) → fastOK (k + 1) r m rules K = true) :
    rightTo N r rules = true := by
  unfold rightTo
  simp only [List.all_eq_true, List.mem_range]
  intro k hk m hm
  exact fastOK_sound _ _ _ _ _ (h k hk m hm)

def TT : List Rule := [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]

set_option maxRecDepth 100000 in
theorem ok_1_0 : fastOK 1 2 0 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_2_0 : fastOK 2 2 0 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_2_1 : fastOK 2 2 1 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_0 : fastOK 3 2 0 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_1 : fastOK 3 2 1 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_2 : fastOK 3 2 2 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_3 : fastOK 3 2 3 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_4 : fastOK 3 2 4 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_5 : fastOK 3 2 5 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_6 : fastOK 3 2 6 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_3_7 : fastOK 3 2 7 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_0 : fastOK 4 2 0 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_1 : fastOK 4 2 1 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_2 : fastOK 4 2 2 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_3 : fastOK 4 2 3 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_4 : fastOK 4 2 4 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_5 : fastOK 4 2 5 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_6 : fastOK 4 2 6 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_7 : fastOK 4 2 7 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_8 : fastOK 4 2 8 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_9 : fastOK 4 2 9 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_10 : fastOK 4 2 10 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_11 : fastOK 4 2 11 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_12 : fastOK 4 2 12 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_13 : fastOK 4 2 13 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_14 : fastOK 4 2 14 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_15 : fastOK 4 2 15 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_16 : fastOK 4 2 16 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_17 : fastOK 4 2 17 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_18 : fastOK 4 2 18 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_19 : fastOK 4 2 19 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_20 : fastOK 4 2 20 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_21 : fastOK 4 2 21 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_22 : fastOK 4 2 22 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_23 : fastOK 4 2 23 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_24 : fastOK 4 2 24 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_25 : fastOK 4 2 25 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_26 : fastOK 4 2 26 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_27 : fastOK 4 2 27 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_28 : fastOK 4 2 28 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_29 : fastOK 4 2 29 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_30 : fastOK 4 2 30 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_31 : fastOK 4 2 31 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_32 : fastOK 4 2 32 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_33 : fastOK 4 2 33 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_34 : fastOK 4 2 34 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_35 : fastOK 4 2 35 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_36 : fastOK 4 2 36 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_37 : fastOK 4 2 37 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_38 : fastOK 4 2 38 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_39 : fastOK 4 2 39 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_40 : fastOK 4 2 40 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_41 : fastOK 4 2 41 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_42 : fastOK 4 2 42 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_43 : fastOK 4 2 43 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_44 : fastOK 4 2 44 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_45 : fastOK 4 2 45 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_46 : fastOK 4 2 46 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_47 : fastOK 4 2 47 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_48 : fastOK 4 2 48 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_49 : fastOK 4 2 49 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_50 : fastOK 4 2 50 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_51 : fastOK 4 2 51 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_52 : fastOK 4 2 52 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_53 : fastOK 4 2 53 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_54 : fastOK 4 2 54 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_55 : fastOK 4 2 55 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_56 : fastOK 4 2 56 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_57 : fastOK 4 2 57 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_58 : fastOK 4 2 58 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_59 : fastOK 4 2 59 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_60 : fastOK 4 2 60 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_61 : fastOK 4 2 61 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_62 : fastOK 4 2 62 TT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_4_63 : fastOK 4 2 63 TT 5 = true := by decide +kernel

theorem all_ok : ∀ k, k < 4 → ∀ m, m < 2 ^ ((k + 1) * ((k + 1) - 1) / 2) → fastOK (k + 1) 2 m TT 5 = true := by
  intro k hk m hm
  interval_cases k
  · have hm2 : m < 1 := hm
    interval_cases m
    exacts [ok_1_0]
  · have hm2 : m < 2 := hm
    interval_cases m
    exacts [ok_2_0, ok_2_1]
  · have hm2 : m < 8 := hm
    interval_cases m
    exacts [ok_3_0, ok_3_1, ok_3_2, ok_3_3, ok_3_4, ok_3_5, ok_3_6, ok_3_7]
  · have hm2 : m < 64 := hm
    interval_cases m
    exacts [ok_4_0, ok_4_1, ok_4_2, ok_4_3, ok_4_4, ok_4_5, ok_4_6, ok_4_7, ok_4_8, ok_4_9, ok_4_10, ok_4_11, ok_4_12, ok_4_13, ok_4_14, ok_4_15, ok_4_16, ok_4_17, ok_4_18, ok_4_19, ok_4_20, ok_4_21, ok_4_22, ok_4_23, ok_4_24, ok_4_25, ok_4_26, ok_4_27, ok_4_28, ok_4_29, ok_4_30, ok_4_31, ok_4_32, ok_4_33, ok_4_34, ok_4_35, ok_4_36, ok_4_37, ok_4_38, ok_4_39, ok_4_40, ok_4_41, ok_4_42, ok_4_43, ok_4_44, ok_4_45, ok_4_46, ok_4_47, ok_4_48, ok_4_49, ok_4_50, ok_4_51, ok_4_52, ok_4_53, ok_4_54, ok_4_55, ok_4_56, ok_4_57, ok_4_58, ok_4_59, ok_4_60, ok_4_61, ok_4_62, ok_4_63]

theorem tt_right : rightTo 4 2 TT = true := rightTo_of 4 2 5 TT all_ok

end PEqualNP.Outside.L_lib_7440_aux

theorem PEqualNP.Outside.L_lib_7440 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.rightTo 4 2 T = true)) := by
  exact ⟨by decide +kernel, PEqualNP.Outside.L_lib_7440_aux.tt_right⟩
