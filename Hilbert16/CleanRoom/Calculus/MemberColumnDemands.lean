import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootAtlasPayments
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberAtlas
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.OwningArrays
/-! # The finite old requests at the safe sheet columns

The working old answer contains the requests of the member and
its backgrounds, the equation members, and the owning context
tails. These are the same requests used at the ordinary sheets.
Source: `03-separation.tex:91–112,149–205`;
`04-calculus.tex:101–127,223–241,280–313,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} (old : Fin v → FrameAtom Co)
  (W : ListRequest m (n + q) k v (Fin.append b u))
  (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
  (e ctx : Fin v) (equation : Fin q → Fin v) (clean : Bool) (t : Finset (OldItem m q)) (d : ℕ)

/-- The requested old labels, words and tails needed to improve
the jet bound of each source at a safe column. -/
structure MemberColumnDemands : Prop where
  words : ∀ (x : Fin v) (w : List (ComplexDerivativeSlot ((n + q) + k))), w.length ≤ d → w ∈ (W.member x).derivatives
  main : itemLabels (contextSymbols S) (rootCore (old e).core).toPacketAtlas clean t .main ⊆ (W.member e).labels
  backgrounds : ∀ l sign (j : Fin m) (α : Space j.val),
    (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels (contextSymbols S) ((old e).core.backgroundAtlas l) true t .main →
      bandUse l sign j α ∈ (W.member e).domainUses
  equations : ∀ s r, itemLabels (contextSymbols S) (memberAtlas (rootCore (old e).core) s)
    (memberClean clean s) t (.equation r) ⊆ (W.member (equation r)).labels
  tails : ∃ (r : ℕ) (long short : Fin m → Fin q → Bool → Fin r → PacketRequest m (n + q) k (Fin.append b u))
    (hLong : ∀ p x im a, TailRequest p (long p x im a)),
      (∀ p x im a, let T := contextSymbols S p (unknownDerivativeSlot n k x im)
        (short p x im a).GrowthExtension (long p x im a) ∧ TailUsesGuarded (long p x im a) ∧
          (T.demand (long p x im a) (hLong p x im a)).Refines (W.member ctx) ∧
          T.sideNeed (long p x im a) (g ctx (T.demand (long p x im a) (hLong p x im a))) ≤ (long p x im a).minimumSideWeight ∧
          ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (short p x im a).derivatives) ∧
      ∀ s p x im y, y ∈ itemLabels (contextSymbols S) (memberAtlas (rootCore (old e).core) s)
        (memberClean clean s) t (.symbol p x im) → ∃ a, y ∈ (short p x im a).labels

end Hilbert16.CleanRoom.Series
