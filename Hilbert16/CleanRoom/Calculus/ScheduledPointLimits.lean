import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.ScheduledPointGrowth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
/-! # Terminal limits at the paid points of a column

At a point inside a band we pass to the common terminal families
of its finite calculation. The comparison can use the current
band or the preceding one on its fringe. In the latter case the
zero-prefix gap transfers the estimate on the same column.
Source: `03-separation.tex:149–172,1199–1209,1335–1354`,
`04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
  {c : CoreConfiguration D S room words} {Dc : DerivativeChain C hm} {far : RateThreshold m}
  {G Lf Lc : ℝ} {sign : Bool} {j : Fin m} {i : ℕ → c.ι} {z : ℕ → ℂ}
  {word : List (ComplexDerivativeSlot (n + k))}

structure PointComparison (c : CoreConfiguration D S room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (G Lf : ℝ) : Prop where
  branches : ZeroPrefixPruned C
  cover : ∀ i z, ForwardTarget c.A far i z →
    (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z
  gaps : ZeroPrefixGapsOn c.request' c.O (fun i z => Lf ≤ familyLead c.A i z)
  reps : BandRepReads c Dc far
  nonnegative : 0 ≤ G
  growth : PaidBandGrowth c Dc far G

structure PaidSequence (c : CoreConfiguration D S room words) (far : RateThreshold m)
    (Lf : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) : Prop where
  inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q)
  ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re
  lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)
  paid : ∀ q, PaidSymbolPoint (c.O.family.test (i q)) sign j (z q)

theorem PointComparison.ordinary (comp : PointComparison c Dc far G Lf)
    (seq : PaidSequence c far Lf sign j i z)
    {L : ℕ} {U : Set (ComplexSpace n)} (coeffs : ZeroCoefficientJetsOn Dc L U)
    (hL : wordBound c.request' ≤ L) (sub : room ⊆ U)
    (cert : PreparedBoundedJointAlong c Dc (ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G + 1}) Lf Lc)
    (hmem : word ∈ c.request'.derivatives) (ordinary : OrdinaryDerivativeWord word) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun q => ‖((c.O.evaluation (i (χ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (χ q)) -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((c.O.family.test (i (χ q))).input (z (χ q)))‖) atTop (𝓝 0) := by
  let A := ((wordBound c.request' : ℝ) + 1) * G + 1
  have hw := length_le_wordBound hmem
  obtain ⟨err, targets⟩ := c.eventually_err_and_targets i z seq.inside seq.ready
  have target : ∀ q, ForwardTarget c.A far (i q) (z q) := fun q => (seq.inside q).2.2.1
  obtain ⟨ψ, hψ, cases⟩ := c.jointSource_preparedBounded Dc (fun x hx => hx.1) cert
    (fun x hx => (readLeaves_good (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨rfl, Or.inl rfl⟩) hx).1)
    sign j i z seq.inside seq.ready seq.lead (word, 0, 0) id A A
    (bandLeaves_subset_readLeaves hw (Set.mem_singleton _) (Set.mem_singleton A))
    (fun _ _ => bandLeaves_subset_readLeaves hw (Set.mem_singleton _) (Set.mem_singleton A))
  rcases cases with ⟨zero, leaves⟩ | ⟨p, next, fr, zero, leaves⟩
  · have reps := comp.reps sign j i z (fun q => ⟨(seq.inside q).1, target q⟩) seq.ready
    have grow := comp.growth sign j i z (fun q => ⟨(seq.inside q).1, target q⟩) seq.ready seq.paid
    obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_limit_of_placedUsing (mode := .bounded) Dc comp.branches comp.cover
      coeffs hL sub hw ordinary i z (fun q => (seq.inside q).1) target seq.ready err reps
      comp.nonnegative grow hψ zero leaves
    exact ⟨ψ ∘ σ, hψ.comp hσ, lim⟩
  · have usable : ∀ q, z (ψ q) ∈ usablePacketBand (c.O.family.test (i (ψ q))) sign p :=
      fun q => ⟨(fr q).1, (fr q).2.2⟩
    have ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (ψ q))).path (z (ψ q)).re :=
      fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hψ.id_le q) (seq.ready (ψ q))
    have reps := comp.reps sign p (i ∘ ψ) (z ∘ ψ) (fun q => ⟨usable q, target (ψ q)⟩) ready
    have grow := comp.growth sign p (i ∘ ψ) (z ∘ ψ) (fun q => ⟨usable q, target (ψ q)⟩) ready
      (fun q => paidSymbolPoint_of_fringe (fr q))
    obtain ⟨σ, hσ, lim⟩ := c.exists_subseq_limit_of_placedUsing (mode := .bounded) Dc comp.branches
      comp.cover coeffs hL sub hw ordinary (i ∘ ψ) (z ∘ ψ) usable (fun q => target (ψ q)) ready
      (hψ.tendsto_atTop.eventually err) reps comp.nonnegative grow (ψ := id) strictMono_id zero leaves
    refine ⟨ψ ∘ σ, hψ.comp hσ, ?_⟩
    exact c.tendsto_next_of_gapOn comp.gaps hmem next (i ∘ ψ ∘ σ) (z ∘ ψ ∘ σ)
      (fun q => complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((c.O.family.test (i (ψ (σ q)))).input (z (ψ (σ q)))))
      (fun q => fr (σ q)) (fun q => seq.lead (ψ (σ q)))
      (fun H common => (hψ.comp hσ).tendsto_atTop.eventually (targets H common))
      (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast hσ.id_le q) (ready (σ q))) lim

#print axioms PointComparison.ordinary

end Hilbert16.CleanRoom.Route
