import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Moving and extending recipe families

A recipe moves unchanged to a preparation that contains its own (its overlay test is the same), and
the recipes of a library extend by one new packet. Source: 03-separation.tex:78–112; 04-calculus.tex:95–127.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A recipe moves unchanged to a preparation that contains its own.
Source: 04-calculus.tex:95–127. -/
def SeedRecipe.mono {C : PacketCore Tag F n b} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) (hmono : ∀ R, (prepare R).Refines (prepare' R)) :
    SeedRecipe Src prepare' refines' Y where
  sourceCount := ρ.sourceCount
  source := ρ.source
  target R' O hPO T E Es hEs := ρ.target R' O ((hmono R').trans hPO) T E Es hEs
  target_lifts R' O hPO T E Es hEs := ρ.target_lifts R' O ((hmono R').trans hPO) T E Es hEs

/-- A moved recipe keeps its seeds (they read only its sources). -/
theorem FrameStateSeeds.mono {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C}
    {prepare prepare' : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) (hmono : ∀ R, (prepare R).Refines (prepare' R))
    (h : FrameStateSeeds D Src prepare refines ρ) :
    FrameStateSeeds D Src prepare' refines' (ρ.mono (refines' := refines') hmono) :=
  h

/-- The recipes of library packets `W` with a new packet `Y` (`none`) added. -/
def SeedRecipe.withNew {C : PacketCore Tag F n b} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {ι : Type}
    {W : ι → FrameAtom C} {Y : FrameAtom C} (ρ : SeedRecipe Src prepare refines Y)
    (ρs : ∀ i, SeedRecipe Src prepare refines (W i)) :
    ∀ o : Option ι, SeedRecipe Src prepare refines (Option.elim o Y W)
  | none => ρ
  | some i => ρs i

end Hilbert16.Blueprint
