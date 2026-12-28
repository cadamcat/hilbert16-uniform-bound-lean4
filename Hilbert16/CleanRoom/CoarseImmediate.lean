import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseCut
import Hilbert16.CleanRoom.CoarseProduct
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedProfile
import Hilbert16.CleanRoom.WidthScale
/-! # The immediate coarse family at a realized floor

Select a single product room before requesting any accuracy.
On this room the retained slot obeys the field tolerance. Its
empty structural list and all the power bounds are fixed for
the resulting family.
Source: `05-elimination.tex:636–673,682–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J : Endpoint source}
  {p : Retention X J} {s : ℕ → ℕ} {w : StageWidth J}

theorem Retention.Starts.identity_family (calculus : Packages.FormulaPacketClosure source)
    (start : p.Starts s) (literal : p.LiteralStart s) (i : Fin (X.d + 1)) (reg : w.Regular J)
    (small : ∀ nz : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz a| ≤ w.current J (J.anchors.point a) ^ N)
    (room : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point)
      pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (M order : ℕ) :
    ∃ D : PrefixData J, ∀ accuracy, Reached source fun E =>
      ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e 0),
        CoarseMember i (Segment.identity X) [] .nil (Layout.identity X).records
          p s w M order accuracy D C L := by
  obtain ⟨pw, power, available⟩ := room
  obtain ⟨U, W, δ, inside, test, pos, fixed⟩ := start.coarse_product calculus i reg small M
  have hits : ∀ᶠ a in atTop, J.anchors.point a ∈ productSet U W := by
    filter_upwards [fixed] with a ha
    exact ha _ (J.anchors.admissible a) (by simpa) (fun _ => rfl)
  obtain ⟨N, tail⟩ := eventually_atTop.mp (hits.and start.project_anchors)
  let t := fun a : ℕ => a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have points (a : ℕ) : J.anchors.point (t a) ∈ productSet U W :=
    (tail _ (Nat.le_add_left N a)).1
  have proj (a : ℕ) : p.project (J.anchors.point (t a)) = X.anchors.point (s (t a)) :=
    (tail _ (Nat.le_add_left N a)).2
  have cut := (calculus.1 (J.history.subsequence t ht).endpoint).2.2 U W inside points
  obtain ⟨positive, lim⟩ := reg.vanishes
  have units := positive.and (lim.eventually (ge_mem_nhds one_pos))
  have restricted := available.cut_of_fixed_radius units pos fixed ht.tendsto_atTop
  exact ⟨(start.restricted ht cut points).unchangedProfile pw,
    start.restricted_regular ht cut points i w M order calculus reg power literal proj test restricted⟩

#print axioms Retention.Starts.identity_family

end Hilbert16.CleanRoom
