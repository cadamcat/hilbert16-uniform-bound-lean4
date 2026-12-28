import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ExactZeroCharts.PacketRequestWitness
/-! # Scalars over a far region of a wide chart

The selected regime of a chart enters every product of an ordinary neighbourhood and a far region. Reads of a root
raw over far regions give its real reads on one product room, and the scalar over such a room is real.
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,95–127,210–241,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}

/-- The selected regime of a chart enters every product of an ordinary neighbourhood and a far region.
Source: `02-flags.tex:33–71`; `04-calculus.tex:46–57,141–158`. -/
theorem regime_enters {C : PacketCore Tag F n b} (A : PacketRegimeWitness C) {U : Set (Space n)} (opened : IsOpen U)
    (contains : b ∈ U) (T : ℝ) : ∀ᶠ q in atTop, A.point q ∈ productSet U (farFree F T) := by
  filter_upwards [A.ordinary_converges.eventually (opened.mem_nhds contains), saturated_farFree A.flag_saturated T]
    with q near far
  refine ⟨near, ?_⟩
  have same : (fun l => A.flag.scale q (F.freeNode l)) = fun l => A.point q (Fin.natAdd n l) := by
    funext l
    rw [A.flag_scale]
    exact Hilbert16.EliminationCharts.packet_real_free_scale C (A.admissible q) l
  rwa [same] at far

/-- Reads of a root raw over far regions give its real reads on one product room.
Source: `04-calculus.tex:46–77,675–687`. -/
theorem AtlasFarReads.rootReads {D : PacketCore Tag F n b} {A : PacketAtlas Tag F n b} (reads : AtlasFarReads D A) :
    ∃ (N : Set (Space n)) (T : ℝ), IsOpen N ∧ b ∈ N ∧ 0 ≤ T ∧ RootReads D A N (farFree F T) := by
  let R : PacketRequest m n k b :=
    { (ExactZeroCharts.packet_request_nonempty m n k b).some with ordinaryDomainRequirements := [] }
  obtain ⟨N, _, opened, inside, _, small⟩ := reads R fun U hU => absurd hU (List.not_mem_nil)
  obtain ⟨T, nonneg, read⟩ := small 0 1 one_pos
  exact ⟨N, T, opened, inside, nonneg, fun v hv p hp sign => ⟨(read v hv p hp sign).choose⟩⟩

theorem RootReads.mono {D : PacketCore Tag F n b} {A : PacketAtlas Tag F n b} {U U' : Set (Space n)} {V V' : Set (Space k)}
    (reads : RootReads D A U V) (left : U' ⊆ U) (right : V' ⊆ V) : RootReads D A U' V' :=
  fun v hv p hp => reads v (left hv) p (right hp)

/-- A scalar on a product of a ball and a connected far region is real as soon as a scalar with the same
atlas and determination is real at one of its points, on an open room.
Source: `04-calculus.tex:210–220,675–687`. -/
theorem wideCore_real {D K : PacketCore Tag F n b} {ρ T : ℝ} {hU : IsOpen (ball b ρ)} {contains : b ∈ ball b ρ}
    {hV : IsOpen (farFree F T)} {inside : productSet (ball b ρ) (farFree F T) ⊆ D.realDomain}
    {reads : RootReads D K.toPacketAtlas (ball b ρ) (farFree F T)}
    (connected : IsPreconnected (farFree F T)) (real : ∀ x ∈ K.realDomain, (K.realFunction x).im = 0)
    {x₀ : Space (n + k)} (own : x₀ ∈ K.realDomain) (lift : ∀ᶠ x in 𝓝 x₀, K.realLift x = D.realLift x) (here : x₀ ∈ productSet (ball b ρ) (farFree F T)) :
    ∀ x ∈ (wideCore D K.toPacketAtlas hU contains hV inside reads).realDomain,
      ((wideCore D K.toPacketAtlas hU contains hV inside reads).realFunction x).im = 0 := by
  let Q := wideCore D K.toPacketAtlas hU contains hV inside reads
  have joined : IsPreconnected (productSet (ball b ρ) (farFree F T) : Set (Space (n + k))) := by
    have image : (productSet (ball b ρ) (farFree F T) : Set (Space (n + k))) =
        (fun y : Space n × Space k => (Fin.append y.1 y.2 : Space (n + k))) '' (ball b ρ ×ˢ farFree F T) := by
      ext x
      constructor
      · intro hx
        exact ⟨(_, _), ⟨hx.1, hx.2⟩, (eq_append x).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact append_mem_productSet.mpr hy
    rw [image]
    refine ((convex_ball b ρ).isPreconnected.prod connected).image _ (Continuous.continuousOn ?_)
    refine continuous_pi fun j => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply l).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply l).comp continuous_snd
  have analytic : AnalyticOnNhd ℝ (fun x => (Q.realFunction x).im) (productSet (ball b ρ) (farFree F T)) := fun x hx =>
    (Complex.imCLM.analyticAt _).comp (Q.realFunction_analytic x hx)
  have zero : (fun x => (Q.realFunction x).im) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [K.realDomain_open.mem_nhds own, (productSet_open _ _ hU hV).mem_nhds here, lift] with x h₁ h₂ h₃
    change (Q.realFunction x).im = 0
    rw [wideCore_agrees rfl h₃ h₂ h₁]
    exact real x h₁
  exact fun x hx => analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero joined here zero hx

#print axioms regime_enters
#print axioms wideCore_real

end Hilbert16.CleanRoom
