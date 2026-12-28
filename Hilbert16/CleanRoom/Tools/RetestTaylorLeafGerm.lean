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
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorIncrement
import Hilbert16.CleanRoom.Tools.RetestTaylorLabels
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The ordinary germ of the retained full Taylor term collection -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- The full retained prefix is the full exponent vector with inserted
zero positions. -/
theorem retainedPrefix_full (α : Space E.m) : p.retainedPrefix le_rfl α = extendScaleCoefficient p.node α := by
  unfold retainedPrefix
  rw [prefixOf_full]
  congr 1
  funext j
  simp [prefixExtend,j.isLt]

/-- Terminal representatives of retained dependent background
coefficients agree on an ordinary neighborhood after projection. -/
theorem backgroundOrdinary_retained (l : Fin E.m) (α : Space E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    (fun t : Space D.n => ((C'.backgroundAtlas (p.node l)).coefficient sign (p.retainedPrefix le_rfl α)).value
      (fun j => (t j : ℂ))) =ᶠ[𝓝 D.b]
    fun t => ((C.backgroundAtlas l).coefficient sign α).value (fun j => (t (p.ordinary j) : ℂ)) := by
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : pi D.b = E.b := funext p.base
  let old := (C.backgroundAtlas l).coefficient sign α
  let new := (C'.backgroundAtlas (p.node l)).coefficient sign (p.retainedPrefix le_rfl α)
  have read := congrArg (fun z => z.coeff (raiseExponent p.node (exponentOfCoordinates E.m α))) retained
  rw [p.reindexSeries_retained,raiseExponent,exponentCoordinates_ofCoordinates] at read
  rw [← p.retainedPrefix_full α] at read
  change ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff (exponentOfCoordinates D.m (p.retainedPrefix le_rfl α)) =
    p.coefficientPullback (((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates E.m α)) at read
  have germ := congrArg Subtype.val read
  apply Germ.coe_eq.mp
  rw [new.coefficient_germ]
  change (((C'.backgroundAtlas (p.node l)).tree.array sign).coeff (exponentOfCoordinates D.m (p.retainedPrefix le_rfl α))).val = _
  rw [germ]
  change (((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates E.m α)).val.compTendsto pi
    (atBase ▸ pi.continuous.continuousAt) = _
  rw [← old.coefficient_germ,Germ.coe_compTendsto]
  rfl

/-- The full ordinary value of one retained Taylor term agrees after
projection. Dependent-only factors use the retained terminal germs;
unused background powers have weight zero. -/
theorem leafTermValue_retained (τ : TaylorTerm E.m E.m) (sign : Bool)
    (dep : TaylorTerm.DependentFactors E.F τ)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    (fun t : Space D.n => leafTermValue C' sign (p.retainedTerm le_rfl τ) (fun j => (t j : ℂ))) =ᶠ[𝓝 D.b]
    fun t => leafTermValue C sign τ (fun j => (t (p.ordinary j) : ℂ)) := by
  have factors : ∀ᶠ t : Space D.n in 𝓝 D.b, ∀ f ∈ τ.factors,
      ((C'.backgroundAtlas (p.node f.1)).coefficient sign (p.retainedPrefix le_rfl f.2)).value (fun j => (t j : ℂ)) =
        ((C.backgroundAtlas f.1).coefficient sign f.2).value (fun j => (t (p.ordinary j) : ℂ)) := by
    have read := (eventually_all_finset τ.factors.toFinset).mpr (fun f hf =>
      p.backgroundOrdinary_retained f.1 f.2 sign (background f.1 (dep.1 f (List.mem_toFinset.mp hf))))
    exact read.mono fun t h f hf => h f (List.mem_toFinset.mpr hf)
  have powers : ∀ᶠ t : Space D.n in 𝓝 D.b, ∀ l : Fin E.m,
    (p.retainedPowers τ.background (p.node l) : ℂ) *
      ((C'.backgroundAtlas (p.node l)).coefficient sign 0).value (fun j => (t j : ℂ)) =
    (τ.background l : ℂ) * ((C.backgroundAtlas l).coefficient sign 0).value (fun j => (t (p.ordinary j) : ℂ)) := by
    apply eventually_all.mpr
    intro l
    by_cases hz : τ.background l = 0
    · exact Eventually.of_forall fun t => by simp [retainedPowers_old,hz]
    · have h := p.backgroundOrdinary_retained l (0 : Space E.m) sign (background l (dep.2 l hz))
      rw [p.retainedPrefix_zero] at h
      filter_upwards [h] with t same
      rw [retainedPowers_old,same]
  filter_upwards [factors,powers] with t hfactor hpower
  unfold leafTermValue retainedTerm
  rw [List.map_map]
  have product : (τ.factors.map (fun f => ((C'.backgroundAtlas (p.node f.1)).coefficient sign (p.retainedPrefix le_rfl f.2)).value
      (fun j => (t j : ℂ)))).prod =
      (τ.factors.map (fun f => ((C.backgroundAtlas f.1).coefficient sign f.2).value (fun j => (t (p.ordinary j) : ℂ)))).prod := by
    congr 1
    exact List.map_congr_left hfactor
  change τ.coeff * _ * Complex.exp (∑ l, (p.retainedPowers τ.background l : ℂ) *
    ((C'.backgroundAtlas l).coefficient sign 0).value (fun j => (t j : ℂ))) = _
  simp only [Function.comp_def]
  rw [product]
  have sum : (∑ l, (p.retainedPowers τ.background l : ℂ) * ((C'.backgroundAtlas l).coefficient sign 0).value
      (fun j => (t j : ℂ))) = ∑ l, (τ.background l : ℂ) *
        ((C.backgroundAtlas l).coefficient sign 0).value (fun j => (t (p.ordinary j) : ℂ)) := by
    let nodes := Finset.univ.map p.node.toEmbedding
    calc
      _ = ∑ l ∈ nodes, (p.retainedPowers τ.background l : ℂ) * ((C'.backgroundAtlas l).coefficient sign 0).value
          (fun j => (t j : ℂ)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ nodes)
        intro q _ missing
        have fresh : q ∉ range p.node := by
          rintro ⟨l,rfl⟩
          exact missing (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩)
        rw [p.retainedPowers_new _ fresh,Nat.cast_zero,zero_mul]
      _ = _ := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun l _ => hpower l
  rw [sum]

/-- The terminal germ of a literal list is independent of its order. -/
theorem leafGerm_perm {T : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
    (X : PacketCore T G N c) (sign : Bool) {xs ys : List (TaylorTerm M M)} (perm : xs.Perm ys) :
    leafGerm X sign xs = leafGerm X sign ys := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun t => (perm.map (fun τ => leafTermValue X sign τ (fun j => (t j : ℂ)))).sum_eq

/-- The selected ordinary germ of a collection of retained terms is the
actual pullback of its original ordinary germ. -/
theorem leafGerm_retained (terms : List (TaylorTerm E.m E.m)) (sign : Bool)
    (dep : ∀ τ ∈ terms, TaylorTerm.DependentFactors E.F τ)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    leafGerm C' sign (terms.map (p.retainedTerm le_rfl)) = p.coefficientPullback (leafGerm C sign terms) := by
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : pi D.b = E.b := funext p.base
  apply Subtype.ext
  change ((fun t : Space D.n => leafValue C' sign (terms.map (p.retainedTerm le_rfl)) (fun j => (t j : ℂ))) : Germ (𝓝 D.b) ℂ) =
    ((fun t : Space E.n => leafValue C sign terms (fun j => (t j : ℂ))) : Germ (𝓝 E.b) ℂ).compTendsto pi
      (atBase ▸ pi.continuous.continuousAt)
  rw [Germ.coe_compTendsto]
  apply Germ.coe_eq.mpr
  have all := (eventually_all_finset terms.toFinset).mpr fun τ hτ =>
    p.leafTermValue_retained τ sign (dep τ (List.mem_toFinset.mp hτ)) background
  filter_upwards [all] with t h
  unfold leafValue
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro τ hτ
  exact h τ (List.mem_toFinset.mpr hτ)

#print axioms backgroundOrdinary_retained
#print axioms leafGerm_retained

end Hilbert16.CleanRoom.Retention
