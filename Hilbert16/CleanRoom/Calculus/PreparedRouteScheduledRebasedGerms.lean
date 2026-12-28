import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inserted ordinary germ on the tested product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.ScheduledRebasedRows

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {m n k M N K : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}
  {G : FlagSignature M K} {T₀ : Type} {b₀ : Space N}
  {P : RealPacketField T₀ G N b₀} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation O} {U : FlagSaturation (Hilbert16.EliminationCharts.packetOrdinaryFlag P.core A)} (r : ScheduledRebasedRows S U)

private theorem free_of_same_shape {a b d e : ℕ} {X : FlagSignature a d} {Y : FlagSignature b e}
    (scales : a = b) (frees : d = e) (shape : HEq X Y)
    {i : Fin b} {j : Fin a} (eq : j.val = i.val) (dep : i ∉ range Y.freeNode) :
    j ∉ range X.freeNode := by
  subst a d
  rw [eq_of_heq shape, Fin.ext eq]
  exact dep

def front : Space U.ordinaryCount →L[ℝ] Space (S.ordinaryCount - n) :=
  coordinateSelector (Fin.castLE r.size)

theorem front_center : r.front U.flag.ordinaryLimit = 0 := by
  funext t
  exact r.center (Fin.castLE r.size t) t.isLt

/-- On the earlier native product the actual added background agrees
near the ordinary center with the same function of the additional
ordinary block as on the numerical insertion.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–155,233–239`. -/
theorem row_germ {T : Type} {X : PacketCore T U.signature U.ordinaryCount U.flag.ordinaryLimit}
    (added : Refinement.Added (P := P) (A := A) U X) (i : Fin S.scaleCount) (j : Fin U.scaleCount)
    (fresh : i ∉ range S.oldNode) (dep : i ∉ range S.signature.freeNode) (eq : j.val = i.val) :
    ∃ h : Space (S.ordinaryCount - n) → ℝ, AnalyticAt ℝ h 0 ∧
      (∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ S.flag.chart →
        S.flag.backgroundValue i (Fin.append u z) = h (FloorPlan.additions S u)) ∧
      (∀ᶠ a in atTop, S.flag.sequence.background a i = h (FloorPlan.additions S (S.flag.ordinary a))) ∧
      ∀ᶠ u in 𝓝 U.flag.ordinaryLimit, ∀ x ∈ X.realDomain, packetOrdinaryInput x = u →
        X.realBackgroundFunction x j = h (r.front u) := by
  obtain ⟨h, an, chart, samples, test⟩ := r.rows i j fresh dep eq
  have dep' := free_of_same_shape r.scales r.frees r.signature eq dep
  obtain ⟨g, hg, V, openV, memV, onChart, real, _⟩ := added j (r.fresh i j fresh eq) dep'
  have analytic : AnalyticAt ℝ (h ∘ r.front) U.flag.ordinaryLimit :=
    (show AnalyticAt ℝ h (r.front U.flag.ordinaryLimit) by rw [r.front_center]; exact an).comp
      (r.front.analyticAt _)
  have agrees : g =ᶠ[𝓝 U.flag.ordinaryLimit] h ∘ r.front := by
    apply FloorPlan.germ_of_flag U.flag hg analytic
    filter_upwards [test, openV.mem_nhds memV] with u hu valid z hz
    have read : packetOrdinaryInput (n := U.ordinaryCount) (k := U.scaleCount) (Fin.append u z) = u :=
      funext fun _ => Fin.append_left _ _ _
    have value := onChart _ hz (read.symm ▸ valid)
    rw [read] at value
    exact value.symm.trans (hu z hz)
  refine ⟨h, an, chart, samples, ?_⟩
  filter_upwards [agrees] with u hu x hx ord
  exact (real x hx).trans ((congrArg g ord).trans hu)

#print axioms row_germ

end Hilbert16.CleanRoom.Route.ScheduledRebasedRows
