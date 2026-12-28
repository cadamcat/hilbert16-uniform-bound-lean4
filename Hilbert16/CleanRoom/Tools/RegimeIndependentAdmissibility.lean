import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCut
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Admissibility on another regime of the same fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

namespace Result

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {d : ℕ} {X : Fin (d+1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}
  {R : RealPacketField Tag F n b} {v : Space (n+k) → ℝ}

/-- The same real result and its positivity test apply at every
anchor regime of the original core. -/
theorem reanchor (h : Result X A v R) (B : PacketRegimeWitness (X 0)) : Result X B v R :=
  ⟨h.1,h.2.1,h.2.2.1,positive_on_cut h.1 h.2.2.1 (realLeadingSeparation h.complex.choose)⟩

end Result

namespace Result

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {d : ℕ} {Y : Fin (d+1) → RealPacketField Tag F n b} {R : RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {v : Space (n+k) → ℝ}

/-- The real formula evaluated at its original anchors has the
ordinary limit of its actual computed positive field. -/
theorem anchor_limit (h : Result (fun i => (Y i).core) B v R) (L : OrdinaryPacketLimit R) :
    Tendsto (fun a => (v (B.point a) : ℂ)) atTop
      (𝓝 (Germ.value ((R.core.tree.array true).coeff 0 : Germ (𝓝 b) ℂ))) := by
  have lim := limit_at_anchors (P := Y 0) (A := B) h.1 L true
  exact lim.congr' ((packetRestriction_eventually_mem_regime h.1 B (PacketRequest.nonempty m n k b).some).mono
    fun a ha => congrArg Complex.ofReal (h.2.2.1 ha))

end Result

namespace StageHistory

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the same field list, every admitted formula is admitted at
any other regime. Each analytic argument was positive on the old
regime, hence has the same ordinary germ, bounds and limiting
tuple on the new regime. -/
theorem admissible_reanchor (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source) (B' : PacketRegimeWitness (Y 0).core)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f) :
    Stage.wellFormed Y B' f := by
  unfold Stage.wellFormed at adm ⊢
  induction f with
  | base | ordinary | const | monomial => trivial
  | add f g hf hg | mul f g hf hg => exact ⟨hf adm.1,hg adm.2⟩
  | deriv j f hf | freeDeriv j f hf => exact hf adm
  | analytic s G U args ih =>
    obtain ⟨openU,ana,real,argsAdm,argsBound,z,hz,lim⟩ := adm
    have read (i : Fin s) :
        PacketFormula.BoundedNear B'.point c (PacketFormula.value Y (args i)) ∧
          Tendsto (fun a => (PacketFormula.value Y (args i) (B'.point a) : ℂ)) atTop (𝓝 (z i)) := by
      obtain ⟨ok,result,pay⟩ := (calculus.1 H.endpoint).1 (args i) (argsAdm i)
      have positive := result.2.2.2 (argsBound i)
      obtain ⟨_,⟨L⟩⟩ := pay positive
      let Q := (H.packet (args i)).get ok
      have old : Result (fun i => (Y i).core) B (PacketFormula.value Y (args i)) Q := result
      have new := old.reanchor B'
      refine ⟨new.boundedNear_of_positive positive,?_⟩
      have oldlim := old.anchor_limit L
      have newlim := new.anchor_limit L
      have known : Tendsto (fun a => (PacketFormula.value Y (args i) (B.point a) : ℂ)) atTop (𝓝 (z i)) :=
        (continuous_apply i).continuousAt.tendsto.comp lim
      rw [tendsto_nhds_unique oldlim known] at newlim
      exact newlim
    exact ⟨openU,ana,real,fun i => ih i (argsAdm i),fun i => (read i).1,z,hz,
      tendsto_pi_nhds.mpr fun i => (read i).2⟩

#print axioms Result.reanchor
#print axioms Result.anchor_limit
#print axioms admissible_reanchor

end StageHistory
end Hilbert16.CleanRoom
