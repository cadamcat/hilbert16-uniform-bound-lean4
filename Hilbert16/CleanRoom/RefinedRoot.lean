import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
/-!
# Retesting the starting chart on an enlarged saturated flag

The added bounded coordinates are initially passive. A retest keeps the
old lateral determinations, inserts unused levels before substitution,
and reads the old ordinary germs through the coordinate projection.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  (source : RootCertificate P A)

namespace Refinement

variable (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)

/-- Rebuild the actual occurrences of the selected scalar on the new flag.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:1038–1051`. -/
def Rebuilt {T : Type} (erase : Fin (m+1) → T → Tag)
    {K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (B : PacketRegimeWitness K) : Prop :=
  Joint.Rebuilt (P := prepareUniform P source.1.uniform) (A := A) source.frame.1
    source.expression S free erase B

def Test {T : Type} (erase : Fin (m+1) → T → Tag)
    (K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit) : Prop :=
  Joint.Test (P := prepareUniform P source.1.uniform) (A := A) source.frame.1
    source.expression S free erase K

/-- The scalar and its datum are selected together on the refined flag.
No context of an unrelated packet enters this test. -/
def Tested : Type 1 :=
  (T : Type) × (erase : Fin (m+1) → T → Tag) ×
    {K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit // Test source S free erase K}

/-- A tested packet whose one-member list is recorded. -/
def RecordedTested : Type 1 :=
  {t : Tested source S free // JointGrowth.Recorded t.2.2.val (fun _ : Fin 1 => t.2.2.val)}

open Classical in
/-- The retest selects a tested packet whose one-member list is recorded. -/
def retest : Option (Tested source S free) :=
  if h : Nonempty (RecordedTested source S free) then some h.some.val else none

end Refinement

namespace Refinement

variable (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)

variable (ok : (retest source S free).isSome)

def tag : Type := ((retest source S free).get ok).1

def core : PacketCore (tag source S free ok) S.signature S.ordinaryCount S.flag.ordinaryLimit :=
  ((retest source S free).get ok).2.2.val

theorem tested : Test source S free ((retest source S free).get ok).2.1 (core source S free ok) :=
  ((retest source S free).get ok).2.2.property

/-- The one-member list of the retested packet is recorded. -/
theorem record : JointGrowth.Recorded (core source S free ok) (fun _ : Fin 1 => core source S free ok) := by
  have key : ∀ (o : Option (Tested source S free)) (h : o.isSome),
      (∀ t, o = some t → JointGrowth.Recorded t.2.2.val (fun _ : Fin 1 => t.2.2.val)) →
        JointGrowth.Recorded (o.get h).2.2.val (fun _ : Fin 1 => (o.get h).2.2.val) :=
    fun o h rec => rec _ (Option.some_get h).symm
  refine key _ ok fun t same => ?_
  unfold retest at same
  split_ifs at same with h
  obtain rfl := Option.some.inj same
  exact h.some.property

theorem tested_slice : slice S free (core source S free ok).freeDomain :=
  (tested source S free ok).2.2.2.2.2.2.1

def anchors : PacketRegimeWitness (core source S free ok) :=
  (tested source S free ok).2.2.2.2.2.2.2.choose_spec.choose

theorem rebuilt : Rebuilt source S free ((retest source S free).get ok).2.1
    (anchors source S free ok) :=
  (tested source S free ok).2.2.2.2.2.2.2.choose_spec.choose_spec.2.2.2

theorem matched : MatchedRooms S.oldNode (anchors source S free ok) :=
  (rebuilt source S free ok).choose_spec.choose_spec.2.2.2.2.2.1

theorem law : UniformDatumLaw (core source S free ok) :=
  (matched source S free ok).uniform

/-- The exact datum selected by the primitive test. -/
def datum : PacketData (core source S free ok) := (matched source S free ok).choose

/-- Install the very datum used to test the refined flag.
It supplies the estimates on the full forward family as well.
Source: `04-calculus.tex:46–77,110–122,1107–1144`. -/
def field : RealPacketField (tag source S free ok) S.signature S.ordinaryCount S.flag.ordinaryLimit where
  core := core source S free ok
  data := datum source S free ok
  path_supply := (datum source S free ok).pathSupply
  value := fun x => ((core source S free ok).realFunction x).re
  analytic := fun x hx => (Complex.reCLM.analyticAt _).comp
    ((core source S free ok).realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [(core source S free ok).realFunction_identity x hx,
      ((tested source S free ok).2.2.1 x hx).2.2.1, Complex.ofReal_re]

theorem positive : (field source S free ok).Positive :=
  (tested source S free ok).2.2.2.2.2.1

def clock (a : ℕ) : ℕ :=
  S.subsequence (a + (tested source S free ok).2.2.2.2.2.2.2.choose)

theorem clock_strict : StrictMono (clock source S free ok) :=
  S.strictMono.comp (show StrictMono (fun a : ℕ =>
    a + (tested source S free ok).2.2.2.2.2.2.2.choose) from
    fun _ _ h => Nat.add_lt_add_right h _)

theorem hit (a : ℕ) : project S free ((anchors source S free ok).point a) =
    A.point (clock source S free ok a) :=
  (tested source S free ok).2.2.2.2.2.2.2.choose_spec.choose_spec.2.2.1 a

end Refinement

end Hilbert16.CleanRoom
