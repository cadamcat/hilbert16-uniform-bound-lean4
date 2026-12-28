import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The free exogenous inputs of a lift

An exogenous coordinate read as a free input has a unique position
in the independent block, since the identity holds on an open room.
Free inputs are read unchanged by every stage map, so this part of
the new layout holds for any lifted history with the same retention.
Source: `05-elimination.tex:84–98,233–245,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem coord_eq_of_near {N : ℕ} {j l : Fin N} {x : Space N}
    (eq : ∀ᶠ y in 𝓝 x, y j = y l) : j = l := by
  let a := (ContinuousLinearMap.proj j : Space N →L[ℝ] ℝ)
  let b := (ContinuousLinearMap.proj l : Space N →L[ℝ] ℝ)
  have same : a = b :=
    (a.hasFDerivAt.congr_of_eventuallyEq (show (⇑b) =ᶠ[𝓝 x] ⇑a from
      eq.mono fun _ h => h.symm)).unique b.hasFDerivAt
  have h := DFunLike.congr_fun same (Pi.single j (1 : ℝ))
  by_contra ne
  simp [a, b, Pi.single_apply, Ne.symm ne] at h

theorem Layout.exogenous_free_position (L : Layout C e r)
    {i : Fin e} {j : Fin J.k} (pos : L.exogenous i = Fin.natAdd J.n j) :
    L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n i)) = Fin.natAdd D.n (Fin.cast C.sameFree j) := by
  refine coord_eq_of_near (x := D.anchors.point 0) ?_
  filter_upwards [D.field.core.realDomain_open.mem_nhds (D.anchors.admissible 0)] with x hx
  have eq := L.unchanged x hx i
  rw [pos, C.read_added_free] at eq
  exact eq.symm

namespace LiftRequest

variable (V : Segment X I E) (p : CommonInputs D E R.mode.fresh)

theorem exogenous_free {i : Fin e} {j : Fin J.k} (pos : L.exogenous i = Fin.natAdd J.n j)
    (x : Space (E.n + E.k)) :
    V.atStart x (R.ambientSlot (L.exogenous i)) =
      x (p.position (L.perm (Fin.castAdd Y.k (Fin.natAdd Y.n i)))) := by
  rw [L.exogenous_free_position pos, pos, ambientSlot, Fin.addCases_right, V.read_added_free,
    CommonInputs.position, Fin.addCases_right, Fin.cast_cast, Fin.cast_cast]
  rfl

theorem thickness_free (keep : p.retains) (thick : R.mode.fresh = 1)
    (retain : V.retention = R.retention) (j : Fin X.k) :
    thicknessOrder thick p (Fin.natAdd (X.n + e) j) = Fin.natAdd E.n (V.oldFree j) := by
  obtain ⟨i, rfl⟩ := (finCongr R.center.2.1.symm).surjective j
  rw [finCongr_apply, thicknessOrder_free p thick keep, L.old, CommonInputs.position,
    Fin.addCases_right]
  apply Fin.ext
  simp only [Segment.oldFree, retain, Fin.val_natAdd, Fin.val_cast, R.free_inputs]

end LiftRequest

#print axioms coord_eq_of_near
#print axioms Layout.exogenous_free_position
#print axioms LiftRequest.exogenous_free
#print axioms LiftRequest.thickness_free

end Hilbert16.CleanRoom
