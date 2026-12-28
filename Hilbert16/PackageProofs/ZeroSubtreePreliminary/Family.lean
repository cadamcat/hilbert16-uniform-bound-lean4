import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.DepthInduction
/-!
# Preliminary decay on the original selected family

The depth induction gives a bound for each selected prefix and each fixed
real order. The selection identities return that bound to the given family
and its actual proxy without changing its path or coupled values.
Source: 03-separation.tex:799–806,1211–1287.
-/

noncomputable section
namespace Hilbert16.PackageProofs.ZeroSubtreePreliminary
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The depth induction applies to each original selected prefix. It gives
separate constants and starts for each member and order.
Source: 03-separation.tex:799–806,1211–1287. -/
theorem zero_family_preliminary
    (selected : ι → SelectedCoupledPrefix V p ell)
    (request : ∀ i, (selected i).request = R)
    (tests : ∀ i, HEq (selected i).test (A.test i))
    (values : ∀ i sign, ((selected i).coupled.packet () sign).value = (G.packet i sign).value)
    (B : CoupledProxyFamily G)
    (zero : ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩) :
    PreliminaryCoupledDecay G B := by
  intro i a _ha
  obtain ⟨M, start, hM, hdecay⟩ := zero_prefix_real_decay (m - p.val) p rfl ell (selected i) zero a _ha
  have hpath : (selected i).test.path = (A.test i).path := by
    have path_eq : ∀ {req₁ req₂ : PacketRequest m n k b}
        {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂},
        req₁ = req₂ → HEq t₁ t₂ → t₁.path = t₂.path := by
      intro req₁ req₂ t₁ t₂ hreq htests
      cases hreq
      exact congrArg (fun t => t.path) (eq_of_heq htests)
    exact path_eq (request i) (tests i)
  refine ⟨M, start, hM, ?_⟩
  intro u hu hz
  have hmem : ∃ sign, (u : ℂ) ∈ coupledDomain (B.narrowing i).geometry sign p := hz
  obtain ⟨sign, hsign⟩ := hmem
  rw [B.value_on i sign hsign, ← values i sign]
  simpa only [hpath] using hdecay sign u hu

end Hilbert16.PackageProofs.ZeroSubtreePreliminary
