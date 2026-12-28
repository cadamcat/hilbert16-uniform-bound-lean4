import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The complete sample of the primitive floor realization

The retained coordinates agree by projection, the additional
inputs by the prescribed matching. The old rows and triangular
recursion determine the entire scale vector.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:593–605,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {R : FloorPlan I}
  {Z : Fin (I.d + 1) → RealPacketField U R.extension.signature
    R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {D : PacketRegimeWitness (Z 0).core} {H : StageHistory source Z D}
  {p : Retention I H.endpoint}

private theorem ord_value {J : Endpoint source} (g : Retention I J)
    (x : Space (J.n + J.k)) (i : Fin I.n) :
    g.project x (Fin.castAdd I.k i) = x (Fin.castAdd J.k (g.ordinary i)) := by
  rw [Retention.project, Fin.append_left]

private theorem free_value {J : Endpoint source} (g : Retention I J)
    (x : Space (J.n + J.k)) (i : Fin I.k) :
    g.project x (Fin.natAdd I.n i) = x (Fin.natAdd J.n (g.free i)) := by
  rw [Retention.project, Fin.append_right]

theorem point_eq (free : p.free = R.free) (ord : p.ordinary = R.extension.retainedOrdinary)
    (a q : ℕ) (hit : p.project (D.point a) = I.anchors.point (R.extension.subsequence q))
    (small : ∀ j, j ∉ range p.ordinary →
      D.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary q j)
    (large : ∀ j, j ∉ range p.free →
      D.point a (Fin.natAdd R.extension.ordinaryCount j) =
        R.extension.flag.sequence.scale q (R.extension.signature.freeNode j)) :
    D.point a = Refinement.point R.extension q := by
  funext l
  induction l using Fin.addCases with
  | left j =>
    refine Eq.trans ?_ (Fin.append_left (R.extension.flag.ordinary q)
      (fun l => R.extension.flag.sequence.scale q (R.extension.signature.freeNode l)) j).symm
    by_cases keep : j ∈ range p.ordinary
    · obtain ⟨i,rfl⟩ := keep
      have eq := congrFun hit (Fin.castAdd I.k i)
      refine ((ord_value p (D.point a) i).symm.trans eq).trans ?_
      rw [ord]
      exact (R.extension.retained_values q i).symm
    exact small j keep
  | right j =>
    refine Eq.trans ?_ (Fin.append_right (R.extension.flag.ordinary q)
      (fun l => R.extension.flag.sequence.scale q (R.extension.signature.freeNode l)) j).symm
    by_cases keep : j ∈ range p.free
    · obtain ⟨i,rfl⟩ := keep
      have eq := congrFun hit (Fin.natAdd I.n i)
      refine ((free_value p (D.point a) i).symm.trans eq).trans ?_
      erw [free, ← R.preserves, R.extension.old_scale]
      change _ = I.anchors.flag.scale _ _
      rw [I.anchors.flag_scale, packet_real_free_scale]
    exact large j keep

theorem scale_eq (node : p.node = R.extension.oldNode)
    (a q : ℕ) (hit : p.project (D.point a) = I.anchors.point (R.extension.subsequence q))
    (read : p.matchesAt (D.point a)) (i : Fin I.m) :
    D.flag.scale a (R.extension.oldNode i) =
      R.extension.flag.sequence.scale q (R.extension.oldNode i) := by
  rw [R.extension.old_scale]
  change _ = I.anchors.flag.scale _ _
  rw [← node]
  have eq := read.1 i
  rw [hit] at eq
  have actual (j : Fin R.extension.scaleCount) :
      D.flag.scale a j = (Z 0).scale (D.point a) j := by
    rw [RealPacketField.scale, dite_eq_left (D.admissible a)]
    exact D.flag_scale a j
  refine (actual _).trans (eq.trans ?_)
  erw [RealPacketField.scale, dite_eq_left (I.anchors.admissible _)]
  exact (I.anchors.flag_scale _ _).symm

#print axioms point_eq
#print axioms scale_eq

end Hilbert16.CleanRoom.FloorPlan
