import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Room
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedSourceRetention
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
/-! # Forward datum laws on smaller product rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The fixed numerical bound transports on the same auxiliary threshold.
The source indices refer to the identical unrestricted sources. -/
private theorem restrict_numericalSourceLoss (D : ProductRoom C)
    (B : DifferentiatedPacketBounds A E) {η c : ℝ} {H : RateThreshold m}
    (loss : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData η c H) :
    NumericalSourceLossBounds A (fun i => D.toEval (E i))
      (D.toDifferentiatedBounds B).toUniformPacketBounds
      (D.toDifferentiatedBounds B).fixedSourceLossData η c H := by
  let U := D.toUniformBounds B.toUniformPacketBounds
  have act (s : PacketSourceIndex U) (z : ℂ) (hz : z ∈ s.active) : z ∈ (D.ofIndex s).active := by
    rwa [← D.ofIndex_active s]
  have join (s : PacketSourceIndex U) := (D.ofIndex_joinIndex s).symm
  have normJet (i : ι) (sign : Bool) (r : NormalizationRequest m) (hr : r ∈ R.normalizations) :
      ((D.toDifferentiatedBounds B).normalization i sign r hr).jet =
        (B.normalization i sign r hr).jet := ProductRoom.castFormulaEvaluation_jet _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z hz ready
    exact loss.cost_large (D.ofIndex s) z (act s z hz) ready
  · intro s hj sign α word hw z hz ready dem dom
    exact loss.cutoff_raw_loss (D.ofIndex s) ((join s).trans hj) sign α word hw z (act s z hz) ready dem dom
  · intro s hj sign j α l req word hw z hz ready dem dom
    exact loss.cutoff_background_raw_loss (D.ofIndex s) ((join s).trans hj) sign j α l req word hw z
      (act s z hz) ready dem dom
  · intro s hj l word hw z hz ready
    exact loss.cutoff_background_loss (D.ofIndex s) ((join s).trans hj) l word hw z (act s z hz) ready
  · intro s c r hr hd hl cos hc mechanism word hw z hz ready
    exact loss.cutoff_rule_loss (D.ofIndex s) c r hr hd hl cos hc
      (D.toMechanism_eq_cutoff mechanism) word hw z (act s z hz) ready
  · intro s hj r hr band word hw z hz ready
    rw [normJet]
    exact loss.cutoff_normalization_loss (D.ofIndex s) ((join s).trans hj) r hr band word hw z (act s z hz) ready
  · intro s hj sign j l hjl z hz ready room
    exact loss.cutoff_scale_loss (D.ofIndex s) ((join s).trans hj) sign j l hjl z (act s z hz) ready room
  · intro s j hj r hr band word hw z hz ready collar
    rw [normJet]
    exact loss.join_normalization_loss (D.ofIndex s) j ((join s).trans hj) r hr band word hw z (act s z hz)
      ready collar
  · intro s j hj r hr band word hw z hz ready room
    rw [normJet]
    exact loss.later_join_normalization_loss (D.ofIndex s) j ((join s).trans hj) r hr band word hw z (act s z hz)
      ready room
  · intro s j hj z hz ready
    exact loss.join_factor_loss (D.ofIndex s) j ((join s).trans hj) z (act s z hz) ready

/-- The restricted datum preserves the forward target and source-loss estimates. -/
theorem fullForwardData_restrictedData (D : ProductRoom C) (P : PacketData C)
    (W : PacketRegimeWitness D.core) (full : FullForwardData P) :
    FullForwardData (D.restrictedData P W) := by
  refine ⟨fun R => full.1 (D.cut R), ?_⟩
  intro R ι A covers rooms seed caps taylor
  obtain ⟨H, far, targets, losses⟩ := full.2 (D.cut R) ι A covers rooms
    (fun i => D.ofFlagEval (seed i)) caps taylor
  refine ⟨H, far, targets, ?_⟩
  intro η positive
  obtain ⟨c, K, hc, numerical, losses⟩ := losses η positive
  exact ⟨c, K, hc, numerical, restrict_numericalSourceLoss D _ losses⟩

/-- Carry the uniform datum law to a smaller product with a retained regime. -/
theorem uniformDatumLaw_on_product (D : ProductRoom C) (law : UniformDatumLaw C)
    (points : PacketRegimeWitness D.core) : UniformDatumLaw D.core := by
  obtain ⟨datum, ⟨supply⟩, cuts, rebase, growth, full⟩ := law
  obtain ⟨stored, domains⟩ := D.restrictedData_sourceRetention datum points cuts rebase
  refine ⟨D.restrictedData datum points, restriction_complexSupply D datum points supply,
    stored, domains, ?_, fullForwardData_restrictedData D datum points full⟩
  intro history label refined
  exact D.toLabelGrowth (growth history label refined)

/-- An actual recut along the retained real regime has its own uniform datum. -/
theorem uniformDatumLaw_recut (law : UniformDatumLaw C) (points : PacketRegimeWitness C)
    {U : Set (Space n)} {V : Set (Space k)} (inside : Inside C U V)
    (inRoom : ∀ a, points.point a ∈ productSet U V) :
    UniformDatumLaw (recut C U V inside) := by
  have covers (y : Space n) (v : Space k) (hy : y ∈ U) (hv : v ∈ V) :
      y ∈ C.ordinaryDomain ∧ v ∈ C.freeDomain := by
    have mem : Fin.append y v ∈ productSet U V := by simp [productSet, hy, hv]
    simpa only [Fin.append_left, Fin.append_right] using
      (C.real_domain_product _).mp (inside.2.2.2 mem)
  let D : ProductRoom C :=
    ⟨U, inside.1, inside.2.1, fun y hy => (covers y _ hy (inRoom 0).2).1,
      V, inside.2.2.1, fun v hv => (covers b v inside.2.1 hv).2⟩
  obtain ⟨W⟩ := D.exists_regime points (Eventually.of_forall fun a => (inRoom a).2)
  exact uniformDatumLaw_on_product D law W

#print axioms fullForwardData_restrictedData
#print axioms uniformDatumLaw_recut

end Hilbert16.CleanRoom
