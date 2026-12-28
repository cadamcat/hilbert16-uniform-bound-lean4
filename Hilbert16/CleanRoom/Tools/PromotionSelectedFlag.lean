import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
/-! # The exact numerical flag of selected calculated fields

The real regime of a fixed packet is determined by its actual
independent anchor inputs. Thus a selected copy with identical
calculated fields also has exactly the selected numerical flag,
including the retained background coordinates. Source:
`02-flags.tex:25–49`, `05-elimination.tex:35–48,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

private theorem flag_eq_of_values {m k : ℕ} {F : FlagSignature m k} {A B : FlagSequence F}
    (scale : A.scale = B.scale) (background : A.background = B.background) : A = B := by
  have limit : A.backgroundLimit = B.backgroundLimit :=
    tendsto_nhds_unique A.background_converges (background.symm ▸ B.background_converges)
  cases A
  cases B
  cases scale
  cases background
  cases limit
  rfl

/-- The selected flag is fixed by the independent anchor points of
the given packet. The logarithm and background evaluations are
those of that same packet. -/
theorem regime_eq_of_points {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {A B : PacketRegimeWitness C} (points : A.point = B.point) : A = B := by
  rcases A with ⟨x,hx,cx,Fx,sx,scaleX,bgX⟩
  rcases B with ⟨y,hy,cy,Fy,sy,scaleY,bgY⟩
  change x = y at points
  subst y
  have scale : Fx.scale = Fy.scale := by
    funext a i
    rw [scaleX,scaleY]
  have background : Fx.background = Fy.background := by
    funext a i
    rw [bgX,bgY]
  have eq := flag_eq_of_values scale background
  subst Fy
  rfl

namespace Endpoint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} {s : ℕ → ℕ}

/-- The same calculated fields and selected actual inputs determine
the complete selected numerical flag. -/
theorem SelectedFields.numeric_flag (h : I.SelectedFields J s) (hs : StrictMono s) :
    HEq (packetOrdinaryFlag J.field.core J.anchors)
      (Hilbert16.FlagSequences.restrictFlag (packetOrdinaryFlag I.field.core I.anchors) s hs) := by
  obtain ⟨B,H,rfl,free,points,time⟩ := h
  have e : B = reindexPacketRegime I.field.core I.anchors s hs := regime_eq_of_points points
  change HEq (packetOrdinaryFlag I.field.core B) _
  rw [e]
  exact heq_of_eq (packetOrdinaryFlag_reindex I.field.core I.anchors s hs)

end Endpoint

#print axioms regime_eq_of_points
#print axioms Endpoint.SelectedFields.numeric_flag

end Hilbert16.CleanRoom
