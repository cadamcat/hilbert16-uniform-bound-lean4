import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointRelative
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
/-! # Composition of the two root primitive Taylor readings

For passive insertions the nonempty Taylor words have zero
increments. Each retained coefficient is the ordinary pullback
at its zero-extended exponent. This operation composes through
commuting retained scale and ordinary positions. Source:
`04-calculus.tex:1091–1133`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {Tag T : Type} {m n k M N L : ℕ} {F : FlagSignature m k} {b : Space n}
  {F' : FlagSignature M L} {b' : Space N} {Q : PacketCore Tag F n b} {Z : PacketCore T F' N b'}

private theorem insertion_map_eq (node : Fin m ↪o Fin M) (e : Retest.FlagInsertion m M)
    (kept : ∀ ν i, exponentCoordinates M (e.map (exponentOfCoordinates m ν)) (node i) = ν i)
    (new : ∀ ν j, j ∉ range node → exponentCoordinates M (e.map (exponentOfCoordinates m ν)) j = 0) :
    ∀ ν, e.map ν = raiseExponent node ν := by
  intro ν
  apply (exponentCoordinateEquiv M).symm.injective
  change exponentCoordinates M (e.map ν) = exponentCoordinates M (raiseExponent node ν)
  rw [raiseExponent,exponentCoordinates_ofCoordinates]
  funext j
  by_cases h : j ∈ range node
  · obtain ⟨i,rfl⟩ := h
    rw [extendScaleCoefficient_old]
    simpa only [exponentOfCoordinates_coordinates] using kept (exponentCoordinates m ν) i
  · rw [extendScaleCoefficient_new _ _ _ h]
    simpa only [exponentOfCoordinates_coordinates] using new (exponentCoordinates m ν) j h

private theorem pullback_value {X : Type} {c d : Retest.OrdinaryChart X}
    (φ : Retest.OrdinaryChartMap c d) (f : ComplexChartGerm d) :
    (ComplexChartMap.pullback φ f).germ.val =
      ((Quotient.out f.germ.val ∘ φ.toFun) : Germ (𝓝 c.point) ℂ) := by
  change f.germ.val.compTendsto φ.toFun (φ.map_point ▸ φ.analytic.continuousAt) = _
  conv_lhs => rw [← Quotient.out_eq f.germ.val]
  exact Germ.coe_compTendsto _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The selected root test of a primitive word supplies the exact
passive relative-array formula at its retained nodes. -/
theorem passiveOccurrenceArrays_of_root_fit
    {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {D : RealFlagCoordinates F' N b'}
    {A : PrimitiveFlagMap model C} {A' : PrimitiveFlagMap model D}
    {node : Fin m ↪o Fin M} {free : Fin k ↪o Fin L} {ord : Fin n ↪ Fin N}
    {π : Space (N+L) → Space (n+k)} {law : UniformDatumLaw Z}
    {ok : (passiveZero D law).isSome} {e : Retest.FlagInsertion m M} {s : ℕ → ℕ}
    (fit : PrimitiveProjection.Fits A A' node free ord π law ok e s)
    {table : PrimitiveTable model} {word : List (Fin a)}
    (old : table.Realized A word Q) (new : table.Realized A' word Z) : PassiveOccurrenceArrays node ord Q Z := by
  obtain ⟨X,c,c',op,embed,ordinary,inc,leaf⟩ :=
    PrimitiveProjection.signed_extraction A A' node free ord π law ok e s fit old new
  let source := pairedArrayInChart c Q.tree.array
  have mapEq := insertion_map_eq node e fit.exponent_coordinates fit.exponent_zero_elsewhere
  have read (sign : Bool) (ν : Retest.FlagExponent M) :
      (Z.tree.array sign).coeff ν = (ComplexChartMap.pullback op.ordinary
        (e.extendCoefficients (source sign).coeff ν)).germ := by
    have zeros (j : Fin n) (μ : Retest.FlagExponent M) : (op.increment sign j).coeff μ = 0 :=
      ComplexChartGerm.ext (inc sign j μ)
    rw [← leaf sign ν,PrimitiveProjection.zero_increment_coefficient op sign zeros,
      Retest.FlagInsertion.coeff_seriesRingHom,embed]
    rfl
  constructor
  · intro sign ν
    have atImage : e.extendCoefficients (source sign).coeff (e.map ν) = (source sign).coeff ν :=
      e.orderEmbedding.injective.extend_apply _ _ _
    rw [← mapEq ν,read,atImage,pullback_value]
    change ((Quotient.out ((Q.tree.array sign).coeff ν).val ∘ op.ordinary.toFun) : Germ (𝓝 b') ℂ) = _
    rw [ordinary]
  · intro sign ν absent
    have outside : ¬ ∃ μ, e.map μ = ν := by
      rintro ⟨μ,eq⟩
      exact absent ⟨μ,(mapEq μ).symm.trans eq⟩
    have value : e.extendCoefficients (source sign).coeff ν = 0 := by
      change Function.extend e.map (source sign).coeff 0 ν = 0
      exact Function.extend_apply' _ _ _ outside
    rw [read,value,map_zero]
    exact map_zero (ComplexChartGerm.ringEquiv _)

variable {m₂ n₂ k₂ : ℕ} {F₂ : FlagSignature m₂ k₂} {b₂ : Space n₂} {T₂ : Type}
  {Z₂ : PacketCore T₂ F₂ n₂ b₂}

private theorem raise_comp (r : Fin m ↪o Fin M) (p : Fin M ↪o Fin m₂) (s : Fin m ↪o Fin m₂)
    (node : ∀ i, p (r i) = s i) (ν : Retest.FlagExponent m) :
    raiseExponent p (raiseExponent r ν) = raiseExponent s ν := by
  apply (exponentCoordinateEquiv m₂).symm.injective
  change exponentCoordinates m₂ (raiseExponent p (raiseExponent r ν)) =
    exponentCoordinates m₂ (raiseExponent s ν)
  simp only [raiseExponent,exponentCoordinates_ofCoordinates]
  funext j
  by_cases h : j ∈ range p
  · obtain ⟨i,rfl⟩ := h
    rw [extendScaleCoefficient_old]
    by_cases h' : i ∈ range r
    · obtain ⟨l,rfl⟩ := h'
      rw [extendScaleCoefficient_old,node,extendScaleCoefficient_old]
    · have outside : p i ∉ range s := by
        rintro ⟨l,hl⟩
        exact h' ⟨l,p.injective ((node l).trans hl)⟩
      rw [extendScaleCoefficient_new _ _ _ h',extendScaleCoefficient_new _ _ _ outside]
  · have outside : j ∉ range s := by
      rintro ⟨l,hl⟩
      exact h ⟨r l,(node l).trans hl⟩
    rw [extendScaleCoefficient_new _ _ _ h,extendScaleCoefficient_new _ _ _ outside]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The two actual passive root extractions compose to the exact
relative passive array, including every coefficient at an earlier
inserted node. -/
theorem PassiveOccurrenceArrays.of_common_root
    (r : Fin m ↪o Fin M) (p : Fin M ↪o Fin m₂) (s : Fin m ↪o Fin m₂)
    (rOrd : Fin n ↪ Fin N) (pOrd : Fin N ↪ Fin n₂) (sOrd : Fin n ↪ Fin n₂)
    (nodes : ∀ i, p (r i) = s i) (ordinary : ∀ i, pOrd (rOrd i) = sOrd i)
    (base : b₂ ∘ pOrd = b') (old : PassiveOccurrenceArrays r rOrd Q Z)
    (new : PassiveOccurrenceArrays s sOrd Q Z₂) : PassiveOccurrenceArrays p pOrd Z Z₂ := by
  let f : Space n₂ → Space N := fun t => t ∘ pOrd
  have cont : Tendsto f (𝓝 b₂) (𝓝 b') := by
    let L : Space n₂ →L[ℝ] Space N := coordinateSelector pOrd
    have eq : L b₂ = b' := base
    exact eq ▸ L.continuous.continuousAt
  constructor
  · intro sign ν
    by_cases earlier : ν ∈ range (raiseExponent r)
    · obtain ⟨μ,rfl⟩ := earlier
      rw [raise_comp r p s nodes,new.1]
      have eq : Quotient.out ((Z.tree.array sign).coeff (raiseExponent r μ)).val =ᶠ[𝓝 b']
          (Quotient.out ((Q.tree.array sign).coeff μ).val ∘ (fun t : Space N => t ∘ rOrd)) :=
        Germ.coe_eq.mp ((Quotient.out_eq _).trans (old.1 sign μ))
      apply Germ.coe_eq.mpr
      filter_upwards [eq.comp_tendsto cont] with x hx
      change Quotient.out ((Q.tree.array sign).coeff μ).val (x ∘ sOrd) =
        Quotient.out ((Z.tree.array sign).coeff (raiseExponent r μ)).val (f x)
      change Quotient.out ((Z.tree.array sign).coeff (raiseExponent r μ)).val (f x) =
        Quotient.out ((Q.tree.array sign).coeff μ).val (f x ∘ rOrd) at hx
      rw [hx]
      exact congrArg (Quotient.out ((Q.tree.array sign).coeff μ).val)
        (funext fun j => congrArg x (ordinary j).symm)
    · have absent : raiseExponent p ν ∉ range (raiseExponent s) := by
        rintro ⟨μ,hμ⟩
        exact earlier ⟨μ,(raiseExponent_strictMono p).injective ((raise_comp r p s nodes μ).trans hμ)⟩
      rw [new.2 sign _ absent,old.2 sign ν earlier]
      have eq : Quotient.out (0 : Germ (𝓝 b') ℂ) =ᶠ[𝓝 b'] (0 : Space N → ℂ) :=
        Germ.coe_eq.mp (Quotient.out_eq _)
      change (0 : Germ (𝓝 b₂) ℂ) = _
      apply Eq.symm
      apply Germ.coe_eq.mpr
      exact eq.comp_tendsto cont
  · intro sign ν outside
    apply new.2 sign ν
    rintro ⟨μ,hμ⟩
    exact outside ⟨raiseExponent r μ,(raise_comp r p s nodes μ).trans hμ⟩

#print axioms passiveOccurrenceArrays_of_root_fit
#print axioms PassiveOccurrenceArrays.of_common_root

end Hilbert16.CleanRoom.Joint
