import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Ordinary analytic functions of the ordinary inputs, with a full map carrying the sidecar

Source: 03-separation.tex:174–204; 04-calculus.tex:95–158,210–285,407–429,623–652.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Two representatives of lifted functions that agree in the function, the lift and the point
have the same value. -/
private theorem representativeAt_value_congr {Tag : Type} {s : ℕ}
    {g g' : LiftedFunction Tag s} {l l' : Tag} {x x' : ComplexSpace s}
    (r : RepresentativeAt g l x) (r' : RepresentativeAt g' l' x')
    (hg : g = g') (hl : l = l') (hx : x = x') : r.value = r'.value := by
  subst hg hl hx
  exact RepresentativeAt.value_eq_of_eq r r' rfl rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. The packet: the ordinary function leaf of `G` over `P` (as in
`Packages.packet_ordinary_function_source`, OrdinaryFunctionSources.lean): `P`'s raw representative types,
backgrounds, background atlas, logarithms, cutoffs, lift and free domain kept literally; leaf values `G` of
the ordinary part at the zero prefix and `0` at the others; the tree the constant array of the germ of `g`.
Its real domain is `P`'s cut to the ordinary part in `U`, which is all of `P`'s by `hroom`, so the flag passes
from `hP` (same domain, same logarithms and backgrounds: `FieldFlagIdentity` reads only those). The map: prepare
`R` to itself (the function has no labels of its own beyond the zero prefix), evaluate `Q`'s raws on a test
of `P` by `G` on the test's ordinary input where it lies in `U` (the leaf's domain) and keep `P`'s background,
logarithm and cutoff evaluations; growth and bounds are those of an analytic function of the ordinary inputs
on rooms whose ordinary closure lies in `U` (finite ordinary rooms, 04-calculus.tex:623–652), with the base's
thresholds and columns. The sidecar: the raw factors of `Q` are bounded by a constant on the rooms
(compact ordinary closures in `U`), so they are within any modulus wherever the base factors are; the other
factors are the base's (as in `PreparedScaleLossTransport.identity`).
Source: 03-separation.tex:174–204; 04-calculus.tex:95–158,210–285,407–429,623–652. -/
/-- **Ordinary analytic functions of the ordinary inputs, with a full map.** For a real field `P` with
a flag `C`, and a function `G` holomorphic on an open complex set `U` containing the ordinary part of
every point of `P`'s real domain, real (`g`) at real points of `U`, there is a real field on `P`'s frame
(the same background atlas, backgrounds, logarithms, lift, free domain and real domain), with the flag
`C`, the value `g` of the ordinary part, and a full map from `P` carrying the factor-transport sidecar.
This is the ordinary-analytic map kind of the terminal atomic frame.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–158,210–285,407–429,623–652. -/
theorem exists_scaledOrdinaryFunction_with_source (P : RealPacketField Tag F n b)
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
  -- The packet of the ordinary function source gives `Q` and the sidecar map.
  obtain ⟨Q, hQ⟩ :=
    Hilbert16.Blueprint.Packages.packet_ordinary_function_source_proof P U hU hbU G hG g hg hreal
  have hsource : OrdinaryFunctionSourceConstruction P U G g hg Q := hQ
  obtain ⟨hpacket, hlift, -, hfree, hdomQ, -, -, -, ⟨M, hM⟩, -, hcutoff⟩ := hQ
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
    hdom, hval, M, hM, hcutoff, hg, hsource⟩

/-- An ordinary analytic field on the full context room, with its evaluation map.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–158,210–285,407–429,623–652. -/
theorem exists_scaledOrdinaryFunction (P : RealPacketField Tag F n b)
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
        ((∀ c r s, (P.core.cutoff c).value r = (P.core.cutoff c).value s) →
          ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s) := by
  obtain ⟨Q, hflag, hatlas, hbackground, hlogarithm, hlift, hfree, hroom, hvalue,
      M, hM, hcutoff, _, _⟩ :=
    exists_scaledOrdinaryFunction_with_source P C hP U hU G hG g hreal hroom
  exact ⟨Q, hflag, hatlas, hbackground, hlogarithm, hlift, hfree, hroom, hvalue,
    M, hM, hcutoff⟩

end Hilbert16.FrameMaps
