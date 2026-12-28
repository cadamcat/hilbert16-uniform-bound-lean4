import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.CoarseRootProduct
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
/-! # The common room of a replay across the added free inputs

The equation for the replayed input map holds at every late admitted
regime. The retained readings provide admission on the common product,
whose free factor keeps the original free slice at the selected anchors.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:233–262,624–626`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

/-- The selected common product preserves a fixed room across the free inputs
outside the original family. -/
theorem admitted_replay_product_root (B : Segment X X W) (C : Segment X J K)
    (p : Retention W K) (s : ℕ → ℕ) (adm : p.Replays s)
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x)))
    (cutsW : W.history.chain.cutsKeepSlices) (cutsK : K.history.chain.cutsKeepSlices) :
    ∃ (N : ℕ) (U : Set (Space K.n)) (V : Set (Space K.k)) (cut : Stage.cuttable K.slots U V),
      (∀ a, K.anchors.point (a + N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, p.project x ∈ W.field.core.realDomain ∧ p.matchesAt x ∧
        C.input x = B.input (p.project x)) ∧
      RoomIn K.anchors.point (fun _ => 1) 0 (frozenSlice K.oldFree K.anchors.point) (productSet U V) := by
  let test := fun x => p.FreeAdmitted x → C.input x = B.input (p.project x)
  have pay (Q : PacketRegimeWitness K.field.core) : ∀ᶠ a in atTop, test (Q.point a) := by
    filter_upwards [compare Q] with a ha hx
    exact (ha hx).self_of_nhds
  obtain ⟨U, V, δ, inside, reads, hδ, coverage⟩ :=
    adm.starts.product_of_regimes_root cutsW cutsK test pay
  obtain ⟨N, late⟩ := eventually_atTop.mp coverage
  have points (a : ℕ) : K.anchors.point (a + N) ∈ productSet U V :=
    late _ (Nat.le_add_left _ _) _ (K.anchors.admissible _) ((dist_self _).trans_lt hδ) (fun _ => rfl)
  have strict : StrictMono (fun a : ℕ => a + N) := fun _ _ hab => Nat.add_lt_add_right hab _
  let selected := K.selectAnchors (fun a => a + N) strict
  have cut : Stage.cuttable K.slots U V := selected.history.restrictions U V inside points
  refine ⟨N, U, V, cut, points, ?_, ?_⟩
  · intro x hx
    obtain ⟨read, holds⟩ := reads x hx
    exact ⟨read.1, read.2, holds ((W.field.core.real_domain_product _).mp read.1).2⟩
  · obtain ⟨r, hr, room⟩ := K.room_frozen_root cutsK strictMono_id
      (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    refine ⟨min r δ, lt_min hr hδ, ?_⟩
    filter_upwards [room, coverage] with a hroom hc x hx
    have near : dist x (K.anchors.point a) < min r δ := by
      simpa only [pow_zero, mul_one] using (mem_ball.mp hx.1)
    refine hc x (hroom ⟨mem_ball.mpr ?_, hx.2⟩) (near.trans_le (min_le_right _ _)) hx.2
    simpa only [Function.comp_id, pow_one, mul_one] using near.trans_le (min_le_left _ _)

#print axioms admitted_replay_product_root

end Hilbert16.CleanRoom.Segment
