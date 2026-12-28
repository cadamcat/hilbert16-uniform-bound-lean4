import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common root comparison of terminal coefficient arrays

Zero insertion of scale exponents and ordinary coordinate pullback
compose exactly. Thus two terminal array tests against the same
root presentation also compare their terminal arrays on the
relative flag, when the retained embeddings commute.
Source: `04-calculus.tex:245–285,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {O E D : Endpoint source} (r : Retention O E) (p : Retention E D) (s : Retention O D)

theorem coefficientPullback_comp (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (f : ComplexOrdinaryGerm O.b) : p.coefficientPullback (r.coefficientPullback f) = s.coefficientPullback f := by
  apply Subtype.ext
  rw [p.coefficientPullback_val,s.coefficientPullback_val]
  let L := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : L D.b = E.b := funext p.base
  have cont : Tendsto L (𝓝 D.b) (𝓝 E.b) := atBase ▸ L.continuous.continuousAt
  have eq : Quotient.out (r.coefficientPullback f).val =ᶠ[𝓝 E.b]
      (Quotient.out f.val ∘ coordinateSelector (𝕜 := ℝ) r.ordinary) := Germ.coe_eq.mp (by
        calc (↑(Quotient.out (r.coefficientPullback f).val) : Germ (𝓝 E.b) ℂ) =
            (r.coefficientPullback f).val := Quotient.out_eq _
          _ = _ := r.coefficientPullback_val f)
  apply Germ.coe_eq.mpr
  filter_upwards [eq.comp_tendsto cont] with x hx
  change Quotient.out (r.coefficientPullback f).val (L x) = Quotient.out f.val (coordinateSelector s.ordinary x)
  change Quotient.out (r.coefficientPullback f).val (L x) =
    Quotient.out f.val (coordinateSelector r.ordinary (L x)) at hx
  rw [hx]
  have harg : coordinateSelector (𝕜 := ℝ) r.ordinary (L x) = coordinateSelector s.ordinary x := by
    funext j
    change x (p.ordinary (r.ordinary j)) = x (s.ordinary j)
    rw [ordinary]
  exact congrArg (Quotient.out f.val) harg

theorem raiseExponent_comp (node : ∀ i, p.node (r.node i) = s.node i) (ν : Retest.FlagExponent O.m) :
    raiseExponent p.node (raiseExponent r.node ν) = raiseExponent s.node ν := by
  apply (exponentCoordinateEquiv D.m).symm.injective
  change exponentCoordinates D.m (raiseExponent p.node (raiseExponent r.node ν)) =
    exponentCoordinates D.m (raiseExponent s.node ν)
  simp only [raiseExponent,exponentCoordinates_ofCoordinates]
  funext j
  by_cases h : j ∈ range p.node
  · obtain ⟨i,rfl⟩ := h
    rw [extendScaleCoefficient_old]
    by_cases h' : i ∈ range r.node
    · obtain ⟨l,rfl⟩ := h'
      rw [extendScaleCoefficient_old,node,extendScaleCoefficient_old]
    · have outside : p.node i ∉ range s.node := by
        rintro ⟨l,hl⟩
        exact h' ⟨l,p.node.injective ((node l).trans hl)⟩
      rw [extendScaleCoefficient_new _ _ _ h',extendScaleCoefficient_new _ _ _ outside]
  · have outside : j ∉ range s.node := by
      rintro ⟨l,hl⟩
      exact h ⟨r.node l,(node l).trans hl⟩
    rw [extendScaleCoefficient_new _ _ _ h,extendScaleCoefficient_new _ _ _ outside]

/-- The signed series reindexing is compatible with composition of the
retained ordinary and scale positions. -/
theorem reindexSeries_comp (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (node : ∀ i, p.node (r.node i) = s.node i)
    (x : HahnSeries (Retest.FlagExponent O.m) (ComplexOrdinaryGerm O.b)) :
    p.reindexSeries (r.reindexSeries x) = s.reindexSeries x := by
  apply HahnSeries.ext
  funext ν
  by_cases h : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := h
    rw [p.reindexSeries_retained]
    by_cases retained : μ ∈ range (raiseExponent r.node)
    · obtain ⟨ξ,rfl⟩ := retained
      rw [r.reindexSeries_retained,r.raiseExponent_comp p s node,s.reindexSeries_retained]
      exact r.coefficientPullback_comp p s ordinary _
    · have outside : raiseExponent p.node μ ∉ range (raiseExponent s.node) := by
        rintro ⟨ξ,hξ⟩
        have e := (r.raiseExponent_comp p s node ξ).trans hξ
        exact retained ⟨ξ,(raiseExponent_strictMono p.node).injective e⟩
      rw [r.reindexSeries_new _ retained,map_zero,s.reindexSeries_new _ outside]
  · have outside : ν ∉ range (raiseExponent s.node) := by
      rintro ⟨ξ,hξ⟩
      exact h ⟨raiseExponent r.node ξ,(r.raiseExponent_comp p s node ξ).trans hξ⟩
    rw [p.reindexSeries_new _ h,s.reindexSeries_new _ outside]

/-- Both root terminal array comparisons imply the actual relative
terminal array comparison. The scalar names are carried by the actual slot embeddings. -/
theorem arrays_of_common_root (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (node : ∀ i, p.node (r.node i) = s.node i)
    (slot : ∀ i, p.slot (r.slot i) = s.slot i) {i : Fin (O.d+1)}
    (old : r.arrays i) (new : s.arrays i) : p.arrays (r.slot i) := by
  apply p.arrays_of_reindexSeries
  intro sign
  rw [slot i,arrays.reindexSeries s new sign,arrays.reindexSeries r old sign,r.reindexSeries_comp p s ordinary node]

#print axioms coefficientPullback_comp
#print axioms raiseExponent_comp
#print axioms reindexSeries_comp
#print axioms arrays_of_common_root

end Hilbert16.CleanRoom.Retention
