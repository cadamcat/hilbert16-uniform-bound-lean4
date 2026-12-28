import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The prescribed order of the corrected thickness layout

The retained lower variables and the appended exogenous variables
keep their respective places. The only fresh independent position
is the first ordinary position. The actual kept layout therefore
has the canonical order used in the chronological comparison.
Source: `05-elimination.tex:233–245,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r} {time : ℕ → ℕ}

/-- The kept positions and the ordered exogenous slots force the
canonical thickness permutation on the actual corrected chart. -/
theorem keepsAt.thickness_order (kept : R.keepsAt M time) (thick : R.mode.fresh = 1)
    (extra : M.exogenous = R.liftSlots L.exogenous)
    (p : CommonInputs D E R.mode.fresh) (pass : p.retains) :
    M.perm = thicknessOrder thick p := by
  obtain ⟨_,_,keep,remaining,_,placed,_,extra',_,_,_⟩ := kept
  obtain ⟨q,hq,ord,free,exo,last,_⟩ := placed
  have eq : q = p := CommonInputs.unique_of_retains q p hq pass
  subst q
  have same (j : Fin e) : remaining j = j := by
    apply L.exogenous.injective
    apply R.ambientSlot_injective
    have read := congrArg (fun f : Fin e ↪ Fin (I.n+I.k) => f j) extra
    exact (extra' j).symm.trans read
  apply Equiv.ext
  intro j
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨a,rfl⟩ := (finCongr R.center.1.symm).surjective j
      induction a using Fin.lastCases with
      | last =>
        apply Fin.ext
        exact (last thick).trans (thicknessOrder_parameter p thick).symm
      | cast j =>
        exact (ord j).symm.trans (thicknessOrder_lower p thick pass j).symm
    | right j =>
      have eq := exo j
      rw [same] at eq
      exact eq.symm.trans (thicknessOrder_extra p thick pass j).symm
  | right j =>
    obtain ⟨a,rfl⟩ := (finCongr R.center.2.1.symm).surjective j
    exact (free a).symm.trans (thicknessOrder_free p thick pass a).symm

#print axioms keepsAt.thickness_order

end Hilbert16.CleanRoom.LiftRequest
