import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ChildIndex
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.InsertOwning
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RawTaylorSupport
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `ImplicitTailAtlases`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- Actual new tails and their complete recursive finite coefficient
rule. Coverage is required on actual admitted numerical graph rooms;
unrelated additional representatives of a larger G are not premises. Each
new root representative is, near each of its points, an old tail sheet
composed with a graph representative of the same tag; the old tail is read
with an old tag having the primitive determination of the erased tag, and
the first band keeps the erased tag itself.
Source: 04-calculus.tex:816–817,839–846,998–1004,1006–1105. -/
structure ImplicitTailAtlases {tails : AmbientCoefficientTails S}
    {basis : OldImplicitTailBasis S} (L : OldImplicitTailLibrary S tails basis)
    (G : LiftedImplicitGraph S R B) where
  atlas : ∀ i, LaterTailAtlas G.Lift F n b (L.start i)
  root_to : ∀ i sign (ρ : ((atlas i).raw sign ⟨L.start i, 0⟩).Representative) y,
    y ∈ ((atlas i).raw sign ⟨L.start i, 0⟩).domain ρ →
    ∃ (a : VectorRepresentativeAt (G.atDepth sign (L.start i))
        (((atlas i).raw sign ⟨L.start i, 0⟩).tag ρ) y) (t : Tag)
      (old : RepresentativeAt ((L.atlas i).raw sign ⟨L.start i, 0⟩) t (ordinaryGraphInput y a.value)),
      S.context.primitiveLift t = G.primitiveLift (((atlas i).raw sign ⟨L.start i, 0⟩).tag ρ) ∧
        (L.start i = S.context.firstBand.castSucc →
          t = G.erase (((atlas i).raw sign ⟨L.start i, 0⟩).tag ρ)) ∧
        ((atlas i).raw sign ⟨L.start i, 0⟩).value ρ =ᶠ[𝓝 y]
          fun z => ((L.atlas i).raw sign ⟨L.start i, 0⟩).value old.representative
            (ordinaryGraphInput z ((G.atDepth sign (L.start i)).value a.representative z))
  admitted : ∀ i sign lift y (a : AdmittedImplicitGraphSample G sign (L.start i) lift y)
    (old : RepresentativeAt ((L.atlas i).raw sign ⟨L.start i, 0⟩) (G.erase lift)
      (ordinaryGraphInput y a.representative.value)),
    ∃ rep : RepresentativeAt ((atlas i).raw sign ⟨L.start i, 0⟩) lift y,
      rep.value = old.value ∧
        ((atlas i).raw sign ⟨L.start i, 0⟩).value rep.representative =ᶠ[𝓝 y]
          (fun z => ((L.atlas i).raw sign ⟨L.start i, 0⟩).value old.representative
            (ordinaryGraphInput z ((G.atDepth sign (L.start i)).value a.representative.representative z)))
  first_children : ∀ i sign band (_hstart : L.start i = band.castSucc),
    (atlas i).tree.children sign band 0 =
      rawOwningTaylorChildren (L.atlas i).tree (fullOwningSeeds P sign band) sign band 0
  graft_to : ∀ i sign band (hstart : L.start i = band.castSucc) a α,
    IsLaterTailLabel (owningTailStart band) α →
      LocalLiftedInclusion ((atlas i).raw sign (PacketLabel.insertOwning band a α))
        ((atlas (L.childIndex i band hstart a)).raw sign α)
  graft_from : ∀ i sign band (hstart : L.start i = band.castSucc) a α,
    IsLaterTailLabel (owningTailStart band) α →
      LocalLiftedInclusion ((atlas (L.childIndex i band hstart a)).raw sign α)
        ((atlas i).raw sign (PacketLabel.insertOwning band a α))
  graft_coefficient : ∀ i sign band (hstart : L.start i = band.castSucc) a (ν : Space m),
    IsLaterTailLabel (owningTailStart band) (PacketLabel.leaf m ν) →
      ((atlas i).tree.array sign).coeff (exponentOfCoordinates m (Function.update ν band a)) =
        ((atlas (L.childIndex i band hstart a)).tree.array sign).coeff (exponentOfCoordinates m ν)
  terminal_coefficient : ∀ i, L.start i = Fin.last m → ∀ sign,
    ((atlas i).tree.array sign).coeff 0 =
      G.ordinary.pullback (((L.atlas i).tree.array sign).coeff 0)
