import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Agreement of the numerical extension and the primitive retest

Use one common subsequence of the primitive, the active output
and each projected center. Check the primitive inputs at the
actual old corrections. The new dependent rows are read on the
same block before any new ordinary calculation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,84–98,
385–400,495–506,593–605,636–673,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I X V Y : Endpoint source}

variable (R : FloorPlan I)

theorem additions_fixed (u v : Space R.extension.ordinaryCount)
    (same : ∀ i, i ∉ range R.extension.retainedOrdinary → u i = v i) :
    additions R.extension u = additions R.extension v := by
  funext j
  rw [additions_apply, additions_apply]
  apply same
  rintro ⟨a, eq⟩
  have large := R.retained a
  rw [eq, Fin.val_castLE] at large
  omega

theorem additions_zero : additions R.extension R.extension.flag.ordinaryLimit = 0 := by
  rw [← map_zero (additions R.extension)]
  exact R.additions_fixed _ _ R.centered

#print axioms additions_fixed
#print axioms additions_zero

/-- Only the corrected inputs in the earlier finite recipe are
tested, with added coordinates held at the selected references.
Source: `04-calculus.tex:1109–1117,1122–1124`, `05-elimination.tex:385–400`. -/
def correctedAt (g : Retention V.first Y) (v t : ℕ → ℕ) : Prop :=
  ∀ (C : Endpoint source) (start : V.first.Earlier C) (later : C.Earlier V),
    C.path.getLast?.map Position.instruction = some .adjust →
    ∃ y : ℕ → Space (Y.n + Y.k),
      (∀ a, g.project (y a) = V.first.inputAt C start
        (C.anchors.point (C.indexAt V later (v a)))) ∧
      (∀ a i, i ∉ range g.position → y a i = Y.anchors.point (t a) i) ∧
      RegimeAt Y.field.core y ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x, dist (Y.field.ordinaryInput x) Y.b < r →
          dist (Y.field.freeInput x) (Y.field.freeInput (y a)) < ε →
          x ∈ Y.field.core.realDomain ∧ g.project x ∈ V.first.field.core.realDomain ∧
          Y.input x = V.first.input (g.project x) ∧ g.matchesAt x

/-- At the selected inputs of the active chart only the added free
coordinates vary in this test of the primitive room. No initial
ordinary radius is prescribed.
Source: `05-elimination.tex:84–98,495–506,649–673`. -/
def addedRoom (D : Set (Space R.extension.freeCount)) (u : ℕ → ℕ) : Prop :=
  ∃ (pw : ℕ) (c : ℝ), 1 ≤ pw ∧ 0 < c ∧ ∀ᶠ a in atTop,
    let ref := fun j => R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j)
    ∀ x : Space R.extension.freeCount, dist x ref < c * R.value (u a) ^ pw →
      (∀ j, x (R.free j) = ref (R.free j)) → x ∈ D

/-- The selected primitive chart realizes the same added rows at the
same inserted positions. All clock matches and actual corrected input
tests precede the choice of ordinary calculations.
Source: `02-flags.tex:94–130,159–188`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:43–48,138–155,593–605,636–673,1009–1015`. -/
def Permitted (B : Segment X I V) (centers : List (ActiveCenter source)) : Prop :=
  let S := R.extension
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d + 1) → RealPacketField U S.signature N c)
    (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D),
    let Y := H.endpoint
    ∃ (g : Retention V.first Y) (s : ℕ → ℕ) (size : N - V.first.n = S.ordinaryCount - I.n),
      g.Primitive s ∧ HEq g.node S.oldNode ∧ HEq g.free R.free ∧
      R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N V.first.n) ∧
      ∃ (u v t : ℕ → ℕ), StrictMono u ∧ StrictMono v ∧ StrictMono t ∧
        (∀ center ∈ centers, ∃ l : ℕ → ℕ, StrictMono l ∧
          ∀ a, center.completed.index (l a) = V.index (v a)) ∧
        (∀ a,
          I.index (S.subsequence (u a)) = V.index (v a) ∧
          S.subsequence (u a) = I.indexAt V B.earlier (v a) ∧
          Y.index (t a) = V.index (v a) ∧
          (∀ j : Fin Y.n, j ∉ range g.ordinary →
            ∀ l : Fin S.ordinaryCount, j.val = l.val →
            Y.field.ordinaryInput (Y.anchors.point (t a)) j = S.flag.ordinary (u a) l) ∧
          ∀ j : Fin S.freeCount, j ∉ range g.free →
            Y.field.freeInput (Y.anchors.point (t a)) j =
              S.flag.sequence.scale (u a) (S.signature.freeNode j)) ∧
        correctedAt (V := V) g v t ∧ R.addedRoom (Z 0).core.freeDomain u

theorem Permitted.rows {B : Segment X I V} {centers : List (ActiveCenter source)}
    (h : R.Permitted B centers) : Rows R.extension (fun _ _ => True) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := h
  exact Rows.forget eq

#print axioms Permitted.rows

variable (B : Segment X I V)

/-- A numerical width on a disjoint clock does not describe
a realization at the chosen references. -/
theorem incompatible_parity (centers : List (ActiveCenter source))
    (even : ∀ a, V.index a % 2 = 0)
    (odd : ∀ a, I.index (R.extension.subsequence a) % 2 = 1) :
    ¬ R.Permitted B centers := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,v,t,_,_,_,_,same,_⟩
  have wrong := odd (u 0)
  rw [(same 0).1,even] at wrong
  contradiction

#print axioms incompatible_parity

end Hilbert16.CleanRoom.FloorPlan
