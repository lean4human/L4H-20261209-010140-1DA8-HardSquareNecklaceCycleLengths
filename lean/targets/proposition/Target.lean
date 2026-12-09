import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Ring.Periodic

/- Copyright 2026 The Omega Institute
   SPDX-License-Identifier: Apache-2.0
   Definitions adapted from TrureTuring commit 780a0667dd08f5c8c192a3aac162200c3af08b9a.
   The definitions below specify the topic proposition. -/

/-- Signed tangent vectors on the circle. -/
inductive D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec where
  | negTwo | negOne | posOne | posTwo

open D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod

def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec.value : Vec → ℤ
  | negTwo => -2 | negOne => -1 | posOne => 1 | posTwo => 2
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec.length : Vec → ℤ
  | negTwo | posTwo => 2
  | negOne | posOne => 1
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec.positive : Vec → Prop
  | posOne | posTwo => True
  | negOne | negTwo => False
private instance (v : Vec) : Decidable v.positive := by cases v <;> simp [Vec.positive] <;> infer_instance
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec.turn : Vec → Vec
  | negTwo => posOne | negOne => posTwo | posOne => negTwo | posTwo => negOne
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec.negate : Vec → Vec
  | negTwo => posTwo | negOne => posOne | posOne => negOne | posTwo => negTwo
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Vec.shorten : Vec → Vec
  | negTwo => negOne | posTwo => posOne | v => v

/-- A position modulo the circumference carries an optional stone vector. -/
abbrev D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Config (n : ℕ) := ZMod n → Option Vec
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.HasStone {n : ℕ} (N : Config n) (p : ZMod n) : Prop := ∃ v, N p = some v
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.clockwiseDistance {n : ℕ} (p q : ZMod n) : ℕ := (q - p).val
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.Consecutive {n : ℕ} (N : Config n) (p q : ZMod n) : Prop :=
  p ≠ q ∧ HasStone N p ∧ HasStone N q ∧
    ∀ r, 0 < clockwiseDistance p r →
      clockwiseDistance p r < clockwiseDistance p q → N r = none
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.PairAdmissible (d : ℤ) (v w : Vec) : Prop :=
  0 < d ∧
  (v.positive ↔ ¬ w.positive) ∧
  (¬ v.positive → w.positive → Odd d) ∧
  (v.positive → ¬ w.positive → Odd (d + v.length + w.length)) ∧
  (v.positive → ¬ w.positive →
    3 ≤ d ∧ (d = 3 → v.length = 1 ∧ w.length = 1))
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.IsNecklace {n : ℕ} (k : ℕ) (N : Config n) : Prop :=
  0 < n ∧
  (∃ S : Finset (ZMod n), S.card = 2 * k ∧ ∀ p, p ∈ S ↔ HasStone N p) ∧
  ∀ p q v w, Consecutive N p q → N p = some v → N q = some w →
    PairAdmissible (clockwiseDistance p q : ℤ) v w
noncomputable def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.jumpTurn (n : ℕ) (N : Config n) : Config n := by
  classical
  exact fun q =>
  if h : ∃ a : ZMod n × Vec, N a.1 = some a.2 ∧ q = a.1 + (a.2.value : ZMod n)
  then some (Classical.choose h).2.turn
  else none
noncomputable def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.fix (n : ℕ) (M : Config n) : Config n := by
  classical
  exact fun p =>
  match M p with
  | none => none
  | some v =>
    if (if v.positive then
        ∃ w, M (p + 3) = some w ∧ ¬ w.positive
      else ∃ w, M (p - 3) = some w ∧ w.positive)
    then some v.shorten else some v
noncomputable def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.necklaceT (n : ℕ) (N : Config n) : Config n :=
  fix n (jumpTurn n N)
def D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.circleIsometryAct {n : ℕ} (g : DihedralGroup n) (N : Config n) : Config n :=
  match g with
  | .r c => fun q => N (q - c)
  | .sr c => fun q => (N (-q + c)).map Vec.negate
instance D5.S3.StatisticalMechanics.HardCore.HardSquareNecklacePeriod.circleIsometrySMul {n : ℕ} : SMul (DihedralGroup n) (Config n) := ⟨circleIsometryAct⟩

/-- Adamaszek, arXiv:1202.1655v2, §7, Conjecture 7.4, in its return-time form. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, Even n → 1 ≤ k → ∀ N : Config n, IsNecklace k N →
    ∃ g : DihedralGroup n, (necklaceT n)^[n - 3 * k] N = g • N
