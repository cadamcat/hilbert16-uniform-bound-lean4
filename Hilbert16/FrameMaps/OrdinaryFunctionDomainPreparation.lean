import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.ScaledOrdinaryFunction
import Hilbert16.FramePolynomial.OrdinaryPreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Data
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Limit
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Packet
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Planned
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Projection
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailData
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Ordinary function fields retaining their actual preparation domains

Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:46–77,95–158,623–652.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FrameMaps
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fixed function input constructs the same full field and data used
by its forward map and all later source capabilities. -/
def ordinaryFunctionSourceField {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input n b) : RealPacketField Tag F n b :=
  RealPacketField.ofCore (I.core P) (I.data P) (I.core_real_imaginary P)

/-- Retain the actual field's ordinary limit, planned estimates, source
capabilities and both evaluation directions on its original data. -/
theorem ordinaryFunctionSourceField_construction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b)
    (I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input n b) :
    OrdinaryFunctionSourceConstruction P I.domain I.value I.realValue I.realAnalytic
      (ordinaryFunctionSourceField P I) := by
  refine ⟨I.packet P (I.data P), rfl, rfl, rfl, I.core_realDomain P,
    I.limit P (I.data P), ?_, ⟨I.projection P⟩,
    ⟨I.map P, I.map_scaleLossTransport P⟩, ?_, I.cutoff_independent P⟩
  · intro E
    exact ⟨I.planned P E⟩
  · intro S
    exact ⟨⟨I.planned P S.planned,
      Hilbert16.OrdinaryPacketPackages.FunctionSource.backgroundTailData P I S.backgrounds⟩⟩

private theorem representativeAt_value_congr {Tag : Type} {s : ℕ}
    {g g' : LiftedFunction Tag s} {l l' : Tag} {x x' : ComplexSpace s}
    (r : RepresentativeAt g l x) (r' : RepresentativeAt g' l' x')
    (hg : g = g') (hl : l = l') (hx : x = x') : r.value = r'.value := by
  subst hg hl hx
  exact RepresentativeAt.value_eq_of_eq r r' rfl rfl


variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fixed ordinary function supplies its complete field and the actual
forward map together with that map's fixed domain pullback certificate.
The certificate is constructed before any library extension or request.
Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:46–77,95–158,623–652. -/
theorem exists_scaledOrdinaryFunction_with_domainPullbacks (P : RealPacketField Tag F n b)
    (C : RealFlagCoordinates F n b) (hP : FieldFlagIdentity P C)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (G : ComplexSpace n → ℂ)
    (hG : DifferentiableOn ℂ G U) (g : Space n → ℝ)
    (hreal : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ U → G (fun j => (t j : ℂ)) = (g t : ℂ))
    (hroom : ∀ x ∈ P.core.realDomain, (fun j => (x (Fin.castAdd k j) : ℂ)) ∈ U) :
    ∃ Q : RealPacketField Tag F n b, FieldFlagIdentity Q C ∧
      Q.core.backgroundAtlas = P.core.backgroundAtlas ∧ Q.core.background = P.core.background ∧
      Q.core.logarithm = P.core.logarithm ∧ Q.core.realLift = P.core.realLift ∧
      Q.core.freeDomain = P.core.freeDomain ∧ Q.core.realDomain = P.core.realDomain ∧
      (∀ x ∈ Q.core.realDomain, Q.value x = g (fun j => x (Fin.castAdd k j))) ∧
      ∃ M : PreparedPacketEvaluationMap P.core Q.core, PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks P.core M.prepare ∧
        ((∀ c r s, (P.core.cutoff c).value r = (P.core.cutoff c).value s) →
          ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s) ∧
        ∃ hg : AnalyticAt ℝ g b, OrdinaryFunctionSourceConstruction P U G g hg Q := by
  -- A covered index gives a real point of `P`; its free part with the germ point as ordinary part
  -- is again a real point of `P`, since `b` is an ordinary point of `P`.
  obtain ⟨q, hq⟩ := hP.covered.exists
  have hfreeIn := ((P.core.real_domain_product _).mp hq).2
  have hxb : (Fin.append b (fun j => C.reference q (Fin.natAdd n j)) : Space (n + k)) ∈
      P.core.realDomain := by
    refine (P.core.real_domain_product _).mpr ⟨?_, ?_⟩
    · have e : (fun j => (Fin.append b (fun j => C.reference q (Fin.natAdd n j)) :
          Space (n + k)) (Fin.castAdd k j)) = b :=
        funext fun j => Fin.append_left _ _ j
      rw [e]
      exact P.core.ordinary_contains
    · have e : (fun j => (Fin.append b (fun j => C.reference q (Fin.natAdd n j)) :
          Space (n + k)) (Fin.natAdd n j)) = fun j => C.reference q (Fin.natAdd n j) :=
        funext fun j => Fin.append_right _ _ j
      rw [e]
      exact hfreeIn
  -- The ordinary part of this real point lies in `U`, so the germ point does too.
  have hbU : (fun j => (b j : ℂ)) ∈ U := by
    have h := hroom _ hxb
    simpa only [Fin.append_left] using h
  -- `G` is analytic on `U`; `g` is its real part on the real points of `U`.
  have hGa : AnalyticAt ℂ G (fun j => (b j : ℂ)) :=
    Hilbert16.AdditivePrimitives.analyticOnNhd_of_differentiableOn_complexSpace hU hG _ hbU
  have hL : AnalyticAt ℝ (fun t : Space n => fun j => (t j : ℂ)) b :=
    analyticAt_pi_iff.2 fun j =>
      (Complex.ofRealCLM.analyticAt _).comp
        ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)
  have hGL : AnalyticAt ℝ (fun t : Space n => G (fun j => (t j : ℂ))) b :=
    AnalyticAt.comp (g := G) (f := fun t : Space n => fun j => (t j : ℂ)) (x := b)
      hGa.restrictScalars hL
  have hLc : Continuous (fun t : Space n => fun j => (t j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  -- Real part of `G ∘ (real embedding)` is real-analytic at `b`.
  have hreG : AnalyticAt ℝ (fun t : Space n => (G (fun j => (t j : ℂ))).re) b :=
    AnalyticAt.comp (g := Complex.reCLM) (f := fun t : Space n => G (fun j => (t j : ℂ)))
      (x := b) (Complex.reCLM.analyticAt _) hGL
  have hg : AnalyticAt ℝ g b := by
    refine hreG.congr ?_
    filter_upwards [(hLc.tendsto b).eventually (hU.mem_nhds hbU)] with t ht
    show (G (fun j => (t j : ℂ))).re = g t
    rw [hreal t ht]
    simp
  let I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input n b := {
    domain := U
    isOpen := hU
    contains := hbU
    value := G
    analytic := Hilbert16.AdditivePrimitives.analyticOnNhd_of_differentiableOn_complexSpace hU hG
    realValue := g
    realAnalytic := hg
    real_eq := hreal }
  let Q := ordinaryFunctionSourceField P I
  have hQ := ordinaryFunctionSourceField_construction P I
  let M : PreparedPacketEvaluationMap P.core Q.core := I.map P
  have hM : PreparedScaleLossTransport M := I.map_scaleLossTransport P
  have hsource : OrdinaryFunctionSourceConstruction P U G g hg Q := hQ
  obtain ⟨hpacket, hlift, -, hfree, hdomQ, -, -, -, _, -, hcutoff⟩ := hQ
  obtain ⟨hflag, -, hval, -, -, -, -, -, -, -⟩ := hpacket
  have hdom : Q.core.realDomain = P.core.realDomain :=
    hdomQ.trans (Set.inter_eq_left.mpr fun x hx => hroom x hx)
  have hFQ : FieldFlagIdentity Q C :=
    { domain := by
        rw [hdom]
        exact hP.domain
      scales := fun x hx => by
        rw [hflag.scale x hx]
        exact hP.scales x (by rwa [hdom] at hx)
      backgrounds := fun x hx i => by
        have hxP : x ∈ P.core.realDomain := by rwa [hdom] at hx
        have hfb : Q.core.firstBand = P.core.firstBand :=
          Fin.ext (Q.core.firstBand_zero.trans P.core.firstBand_zero.symm)
        calc (Q.core.realBackground x hx i).value
            = (P.core.realBackground x hxP i).value :=
              representativeAt_value_congr _ _ (by rw [hfb, hflag.background])
                (congrFun hlift x) rfl
          _ = (C.background (fun j => x (Fin.castAdd k j)) i : ℂ) := hP.backgrounds x hxP i
      covered := by
        rw [hdom]
        exact hP.covered }
  exact ⟨Q, hFQ, hflag.background_atlas, hflag.background, hflag.logarithm, hlift, hfree,
    hdom, hval, M, hM,
    Hilbert16.FramePolynomial.preparationDomainPullbacks_ordinaryFunction P.core P I,
    hcutoff, hg, hsource⟩

end Hilbert16.FrameMaps
