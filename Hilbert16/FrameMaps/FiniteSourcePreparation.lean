import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FrameMaps.LiteralLibraryPreparation
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Literal preparations of a finite family of source requests

Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,245–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FrameMaps
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Add each fixed source request by the three branches of a literal map
extension. The prefix preparation is retained on both original and source
inputs. -/
def frameFiniteSourceLibraryPreparation :
    (r : ℕ) → (PacketRequest m n k b → PacketRequest m n k b) →
    (Fin r → PacketRequest m n k b → PacketRequest m n k b) →
    PacketRequest m n k b → PacketRequest m n k b
  | 0, prepare, _ => prepare
  | r + 1, prepare, source =>
      let preparedPrefix := frameFiniteSourceLibraryPreparation r prepare (fun j => source j.castSucc)
      fun R => OwningSymbols.unionReq
        (OwningSymbols.unionReq (preparedPrefix R) (source (Fin.last r) R))
        (preparedPrefix (source (Fin.last r) R))

/-- The finite map library has exactly the recursive preparation of its
actual raised source requests. No core or independently chosen map is
identified in this equation.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,245–354. -/
theorem frameFiniteMapLibraryPreparation_eq_sources (r : ℕ) :
    ∀ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (P Q : Fin r → PacketCore Tag F n b)
      (M : ∀ j, PreparedPacketEvaluationMap (P j) (Q j))
      (growth : Fin r → PacketRequest m n k b → ℝ)
      (source : Fin r → PacketRequest m n k b → PacketRequest m n k b),
      (∀ j R, (M j).prepare ((M j).raised (growth j) R) = source j R) →
      frameFiniteMapLibraryPreparation r prepare P Q M growth =
        frameFiniteSourceLibraryPreparation r prepare source := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
      intro prepare P Q M growth source hsource
      simp only [frameFiniteMapLibraryPreparation, frameFiniteSourceLibraryPreparation]
      rw [ih prepare (fun j => P j.castSucc) (fun j => Q j.castSucc)
        (fun j => M j.castSucc) (fun j => growth j.castSucc)
        (fun j => source j.castSucc) (fun j => hsource j.castSucc)]
      funext R
      dsimp only [frameMapLibraryPreparation]
      rw [hsource]

end Hilbert16.FrameMaps
