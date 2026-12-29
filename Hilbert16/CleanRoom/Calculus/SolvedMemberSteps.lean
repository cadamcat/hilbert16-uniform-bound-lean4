import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.CleanRoom.Calculus.AtlasPayments
/-! # What an old answer pays for the steps of one member

An old answer pays on the trials through the sheets the transitions of the sources of the atlas of one member and of each of its
backgrounds, where the old members ask them: the main source at the old member of the same index, with the uses of the bands of the
backgrounds at nonzero prefixes, the equations at their members and the owning symbols in tail requests of the context member. Where
the read terms are trimmed the transitions are given. All steps are read at one threshold and one constant.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,494–537,795–855`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.RetestCompatibility.DerivativePassive (retainedSymbols_sources)
open Hilbert16.ExponentialMonomial (castLeaf)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- Where the old transition of a step of one source of an atlas of a member is asked: the main source of the member and of its
backgrounds at the old member of the same index, with the use of the band of a background at a nonzero prefix, the equations at their
members, and the owning symbols in given lists. -/
def OldStepAsked (W : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (x : Fin v) (equation : Fin q → Fin v)
    (symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)) : Option (Fin m) → Source m q → TransitionRequest m → Prop
  | none, .main, τ => τ ∈ (W x).transitions
  | some l, .main, τ => τ ∈ (W x).transitions ∧ (τ.prefixValues ≠ 0 → bandUse l τ.sign τ.band τ.prefixValues ∈ (W x).domainUses)
  | _, .equation r, τ => τ ∈ (W (equation r)).transitions
  | _, .symbol j i im, τ => τ ∈ symbolAsk j i im

namespace SheetService

end SheetService

end Hilbert16.CleanRoom.Series
