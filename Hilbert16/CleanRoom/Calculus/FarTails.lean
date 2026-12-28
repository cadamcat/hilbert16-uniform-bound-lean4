import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarFamily
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.TargetProduct
import Hilbert16.RequestRooms.AngularRooms
/-! # Tails of target sequences from free inputs far along the paths

The free inputs of a target sequence are the free scales of its saturated flag (`PacketTargets.point_natAdd_eq_scale`).
A saturated sequence is regular (`Saturated.regularBlocks`), so from some index on it is read by one controlled family
of tuned paths, one member per index, whose working anchors are the anchors of the paths, where the free logarithms are
the logarithms of the free scales of the sequence, and whose common far thresholds are ready after the backstep of all
late members (`RegularBlocks.exists_family`). Free inputs far along the paths of controlled families of a request
therefore keep a tail of every target sequence: the member of a late index is at its anchor past its backstep, where
the threshold of the family is ready (`FarPathFree.freeTails`).
Source: `02-flags.tex:33–71,288–350,467–493`; `03-separation.tex:78–112`; `04-calculus.tex:34–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Free inputs far along the paths of controlled families keep a tail of every target sequence of every core.
Source: `02-flags.tex:33–71,288–350,467–493`; `04-calculus.tex:34–77`. -/
theorem FarPathFree.freeTails {W : Set (Space k)} (far : FarPathFree F b W) (hm : 0 < m) {Tag : Type}
    (C : PacketCore Tag F n b) : Target.FreeTails C W := by
  intro R A
  obtain ⟨R', _, families⟩ := far R
  obtain ⟨first, S, -, -, tests, ready⟩ := A.flag_saturated.regularBlocks.exists_family hm R'
  obtain ⟨H, common, inside⟩ := families R' ℕ S (PacketRequest.refines_refl R')
  obtain ⟨q₀, late⟩ := eventually_atTop.mp (ready H common)
  refine eventually_atTop.mpr ⟨q₀ + first, fun a ha => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, a = q + first := ⟨a - first, by omega⟩
  obtain ⟨-, working, -, logs, -⟩ := tests q
  have past : (S.test q).workingAnchor - R'.backstep < (S.test q).workingAnchor := by
    linarith [R'.backstep_positive]
  have h := inside q _ past (late q (by omega) _ past)
  have same : packetFreeInput (A.point (q + first)) =
      fun j : Fin k => (Complex.exp ((S.test q).path.freeLog (S.test q).workingAnchor j)).re := by
    funext l
    have point := pathFreePoint_eq (S.test q).path (t := (S.test q).workingAnchor)
      (by rw [working]; exact (S.test q).path.anchor_after_start) l
    change A.point (q + first) (Fin.natAdd n l) = pathFreePoint (S.test q).path (S.test q).workingAnchor l
    rw [point, working, logs l, Real.exp_log (A.flag.positive _ _), A.point_natAdd_eq_scale]
  rw [same]
  exact h

#print axioms FarPathFree.freeTails

end Hilbert16.CleanRoom
