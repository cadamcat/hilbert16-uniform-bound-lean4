import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarConnected
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.WideChart
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # A regular square over a whole far region

The equations of a square whose chart has a wide frame are defined and real over one product of a ball and
a far region, whatever cuts the real rooms of the stages have had. There they satisfy the estimates of the
real square at every point.
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,197–241,540–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag T₀ : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The square of a system over a ball and a far region inside a packet with the frame of its context.
Source: `04-calculus.tex:46–77,197–241,675–687`. -/
structure WideSquare (S : RealSquarePacketSystem P) (W : WideChart S.context) where
  square : CoreSquare P
  radius : ℝ
  radius_positive : 0 < radius
  level : ℝ
  level_nonneg : 0 ≤ level
  inside : Inside W.chart (ball (Fin.append b u) radius) (farFree F level)
  context : square.context = recut W.chart _ _ inside
  core_domain : ∀ c, (square.core c).realDomain = productSet (ball (Fin.append b u) radius) (farFree F level)
  agrees : ∀ c, ∀ x ∈ productSet (ball (Fin.append b u) radius) (farFree F level), x ∈ S.context.realDomain →
    x ∈ (S.tuple.core c).realDomain →
    (square.core c).realFunction x = (S.tuple.core c).realFunction x
  reads : square.RegionReads
  connected : IsPreconnected (farFree F level)

/-- The first-band atlas estimates extend the actual equations to a
common ordinary neighbourhood and a far region.
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem exists_wideSquare_of_farReads (S : RealSquarePacketSystem P) (W : WideChart S.context)
    (far : ∀ c, AtlasFarReads W.chart (S.tuple.core c).toPacketAtlas)
    (floor : ℝ) : ∃ X : WideSquare S W, floor ≤ X.level := by
  classical
  let D := W.chart
  let anchors := S.contextData.regime
  choose N T opened contains nonneg reads using fun c => (far c).rootReads
  have near : (D.ordinaryDomain ∩ ⋂ c, N c) ∈ 𝓝 (Fin.append b u) :=
    (D.ordinaryDomain_open.inter (isOpen_iInter_of_finite opened)).mem_nhds
      ⟨D.ordinary_contains, mem_iInter.mpr contains⟩
  obtain ⟨ρ, positive, fit⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨T₁, connected⟩ := eventually_atTop.mp (isPreconnected_farFree anchors.flag_saturated)
  let level := max (max floor T₁) (W.level + ∑ c, T c)
  have sumNonneg : 0 ≤ ∑ c, T c := Finset.sum_nonneg fun c _ => nonneg c
  have levelNonneg : 0 ≤ level := le_max_of_le_right (add_nonneg W.level_nonneg sumNonneg)
  have region : farFree F level ⊆ D.freeDomain := (farFree_mono F W.level_nonneg
    ((le_add_of_nonneg_right sumNonneg).trans (le_max_right _ _))).trans W.region
  have regionOf (c : Fin q) : farFree F level ⊆ farFree F (T c) := farFree_mono F (nonneg c)
    (((Finset.single_le_sum (f := T) (fun c _ => nonneg c) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_left W.level_nonneg)).trans (le_max_right _ _))
  let U := ball (Fin.append b u) ρ
  let V := farFree F level
  have openV : IsOpen V := isOpen_farFree F level
  have center : Fin.append b u ∈ U := mem_ball_self positive
  have room : productSet U V ⊆ D.realDomain := fun x hx =>
    (D.real_domain_product x).mpr ⟨(fit hx.1).1, region hx.2⟩
  have cut : Inside D U V := ⟨isOpen_ball, center, openV, room⟩
  have own (c : Fin q) : RootReads D (S.tuple.core c).toPacketAtlas U V :=
    (reads c).mono (fun x hx => mem_iInter.mp (fit hx).2 c) (regionOf c)
  have lift (c : Fin q) (x : Space ((n + q) + k)) (hx : x ∈ S.context.realDomain) :
      (S.tuple.core c).realLift x = D.realLift x := (congrFun (S.tuple.lift c) x).trans (W.lift x hx).symm
  have level₁ : T₁ ≤ level := (le_max_right _ _).trans (le_max_left _ _)
  let core (c : Fin q) := wideCore D (S.tuple.core c).toPacketAtlas isOpen_ball center openV room (own c)
  let square : CoreSquare P := {
    context := recut D U V cut
    core := core
    background := fun _ => rfl
    logarithm := fun _ => rfl
    lift := fun _ => rfl
    free_domain := fun _ => rfl
    atlas := fun c => by
      change (S.tuple.core c).toPacketAtlas = _
      exact congrArg PacketCore.toPacketAtlas (S.equations c)
    real_values := fun c => by
      -- the anchors lie in both rooms
      obtain ⟨a, enter, ordinary⟩ := ((regime_enters anchors isOpen_ball center level).and
        (anchors.ordinary_converges.eventually
          ((S.tuple.core c).ordinaryDomain_open.mem_nhds (S.tuple.core c).ordinary_contains))).exists
      have member : anchors.point a ∈ (S.tuple.core c).realDomain := by
        refine ((S.tuple.core c).real_domain_product _).mpr ⟨ordinary, ?_⟩
        rw [S.tuple.free_domain c]
        exact ((S.context.real_domain_product _).mp (anchors.admissible a)).2
      exact wideCore_real (connected level level₁) (S.real_values c) member
        (Filter.mem_of_superset (S.context.realDomain_open.mem_nhds (anchors.admissible a)) fun x hx => lift c x hx) enter }
  have cutReads (c : Fin q) : AtlasFarReads square.context (square.core c).toPacketAtlas := far c
  refine ⟨{
    square := square
    radius := ρ
    radius_positive := positive
    level := level
    level_nonneg := levelNonneg
    inside := cut
    context := rfl
    core_domain := fun _ => rfl
    agrees := fun c x hx inS hK => wideCore_agrees (reads := own c) rfl (lift c x inS) hx hK
    reads := CoreSquare.regionReads square levelNonneg subset_rfl cutReads
    connected := connected level level₁ }, (le_max_left _ _).trans (le_max_left _ _)⟩

/-- A square whose context has a wide frame extends over a far region.
Source: `02-flags.tex:33–71,305–322`; `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem exists_wideSquare (S : RealSquarePacketSystem P) (W : WideChart S.context)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} (large : 2 < power)
    (serve : ServesFrame W.chart mark order power) (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart power mark)
    (floor : ℝ) : ∃ X : WideSquare S W, floor ≤ X.level :=
  exists_wideSquare_of_farReads S W (fun c =>
    (laws c).farReads large serve W.slow S.contextData.regime W.level_nonneg W.region
      ((S.tuple.background c).trans W.background.symm) ((S.tuple.logarithm c).trans W.logarithm.symm)) floor

#print axioms exists_wideSquare_of_farReads
#print axioms exists_wideSquare

end Hilbert16.CleanRoom
