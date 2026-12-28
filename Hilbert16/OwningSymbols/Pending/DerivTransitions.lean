import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.Pending.DerivFringeChildGrowth
import Hilbert16.OwningSymbols.Pending.DerivGrowthShape
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Transitions of derivative tails

Source: 04-calculus.tex:280–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/- Proof sketch (04-calculus.tex:356–402 with the product estimate 280–313). Output transition
`t` (band `j`, prefix `α`, budget `M`); output truncation: the source truncation of the
derivative tree at `M` (cutoff `max 0 M + 1`, so `truncation_terms`). Differentiating the tail
transition at `(j, α)` (budget `lowBudget M (lowest child of the band-j symbol)`) gives
`D f_α = Σ_a W^a (D f_{α,a} + a f_{α,a} σ_j) + D r`, with `D r` bounded by the tail estimate at the
extended word; `σ_j = Σ_c W^c s_{j,c} + ρ` by the band-`j` symbol transition at prefix `0` (budget
`lowBudget M (lowest tail child at α)`). For `p ≤ q < j` the mixed products `λ_q f_λ s_{q,μ}` over
the contributing fiber pairs expand by the tail and symbol transitions at `(j, λ)`, `(j, μ)`
(budgets from `derivTailTransitions`, `derivSymbolTransitions`) through
`independentJet_product_remainder_bound`. A fiber pair whose other factor vanishes (off its
prefix `prefixFamily`/`weightFamily` are `liftedConstant 0`, represented everywhere, with zero
children) still needs the nonzero factor's representatives on the fringe: the tail transition at
`(j, λ)` is requested whenever `λ` lies under the prefix `π`, and the symbol transition at `(j, μ)`
whenever `μ` lies under the zero prefix of band `q`, each without the other side's condition
(`derivTailTransitions`, `derivSymbolTransitions`, as `derivTailFiberLabels`). The output
children (level `j + 1`) also have mixed parts at the output band `q = j` itself: for those
fiber pairs the tail transition at `(j, λ)` is requested too (`derivTailTransitions` takes every
band `q ≤ j`), also when the band-`j` symbol label is off its zero prefix (the symbol factor is
then zero, the tail factor still needs its children's representatives on the fringe). The output
child at `a` (a term of the derivative tree's truncation) is
`liftedAdd (liftedIndependentJet (tail raw at the child)) (mixed part)` beyond `p`
(`derivRaw_representativeAt`): the mixed part is represented from the factor transitions
(`deriv_mixed_source_child_factor_coverage`); the tail raw at the child, also where `a` is
only a raw product child (there its value is zero by `PacketAtlas.absent_raw`, but it still
needs a representative), is represented on the fringe by `(L i).domain_uses` at the use of
`derivChildUses` for `a ∈ derivSourceChildren T.atlas (symAtlas T.atlas σ) p t`
(`deriv_source_child_components`, both truncations having cutoff `max 0 t.budget + 1`), with
the tag `((L i).raw …).lift = (E i).lift` at the child's level (`TailEvalOn.lift`,
`terminal_lift` at the last band), the same as the output's. All retained terms with exponent below the output
cutoff are retained by the input truncations (`a < lowBudget …`, as for products); the retained
terms above it, `a W^a f_a ρ` and the product remainders are `≤ C e^{-M Re Z_j}` using the child
growth on the fringe (`ht`, `hs` with `next_phase_growth_at_margin`, side weight `need`), weight
jets (`transitionWeightJet_family_small_loss`, `weighted_child_jet_norm_le`) and parents bounded
through their expansions. The symbol transitions retain only children below
`max 0 budget + 1` (`hsterms`), which are requested (`transitionLabels`).
Terminal children (last band, `t.band.val + 1 = m`, children at `Fin.last m`) have
constant jet bounds. The tail and symbol fringe uses provide their coefficient
keys in the selected cut `derivCutLabels … R`.
`leafRoomRequestSelected_terminal` (with
`T.atlas`, `derivAtlas T slot σ` or `symAtlas T.atlas σ q`, all in `derivLeafAtlases`) gives
`ρ > 0` with `(derivLeafDemand … R hR).ordinary.larger ⊆ ball (germPoint b) (2ρ)` and
`closedBall (germPoint b) (3ρ)` inside the coefficient domain. By `hW` (last conjunct of
`Refines`) and `PacketTest.full_ordinary_range` the ordinary part of every test input lies in the
compact `closedBall (germPoint b) (2ρ)`; there the leaf raw is its coefficient
(`PacketAtlas.terminal_identity`), so `ordinaryCoefficient_jet_bounded`
(PacketCalculus/Pending/OrdinaryCoefficientJetBound.lean:114) bounds its jets for the finitely
many words of `W.derivatives` (as `leaf_bound_step`, Pending/BackgroundLabelBounds.lean:354–421).
A constant `M` is `≤ η Re Z_j + M` on the fringe, so the terminal children enter the same
estimate. -/
open Hilbert16.ExponentialMonomial Filter Topology

private theorem deriv_norm_le_exp_logPlusNorm (z : ℂ) :
    ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖z‖)) := (Real.exp_log hpos).symm
    _ = Real.exp (logPlusNorm z) := rfl

private lemma terminal_deriv_leaf_jet_bound
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {V : PacketAtlas Tag F n b} (hV : V ∈ derivLeafAtlases T slot σ)
    (hW : (derivLeafDemand T slot σ R hR).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a))
    {S : PacketRequest m n k b} (L : ∀ a, TailEvalOn S V (E a))
    (sign : Bool) (ν : Space m)
    (hl : (sign, PacketLabel.leaf m ν) ∈ derivCutLabels T slot σ R)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (i : ι) (j : Fin m) (sign' : Bool) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign' j).domain →
        z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
        logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  obtain ⟨ρ, hρ, hball, hclosed⟩ :=
    leafRoomRequestSelected_terminal (Vs := derivLeafAtlases T slot σ) hV
      (derivCutLabels T slot σ R) (derivDemand T slot σ R hR) sign ν hl
  let K := Metric.closedBall (germPoint b) (2 * ρ)
  have hK : IsCompact K := isCompact_closedBall (germPoint b) (2 * ρ)
  have hKA : K ⊆ (V.coefficient sign ν).domain := by
    intro x hx
    apply hclosed
    rw [Metric.mem_closedBall] at hx ⊢
    linarith
  obtain ⟨M₀, hM₀⟩ := ordinaryCoefficient_jet_bounded
    (V.coefficient sign ν) hK hKA word
  refine ⟨max 0 (Real.log (max 1 M₀)), le_max_left 0 _, ?_⟩
  intro i j sign' z hzRoom hzDomain
  obtain ⟨U, r, hUopen, hzU, htag, hlocal⟩ :=
    ((L i).raw sign (PacketLabel.leaf m ν)).locally_represented z hzDomain
  have hordinary := (A.test i).room_ordinary_range hzRoom |>.2
  rcases hW with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hWlarger, _⟩
  have hball' := hball (hWlarger hordinary)
  have hKval : (A.test i).ordinary.value z ∈ K := Metric.ball_subset_closedBall hball'
  have hinputK : ordinaryProjection ((A.test i).input z) ∈ K := by
    rw [ordinaryProjection_test_input]
    exact hKval
  have hinputCoeff : ordinaryProjection ((A.test i).input z) ∈
      (V.coefficient sign ν).domain := hKA hinputK
  have hinputRaw : (A.test i).input z ∈ (V.raw sign (PacketLabel.leaf m ν)).domain r :=
    (hlocal z ⟨hzU, hzDomain⟩).1
  let O := (V.raw sign (PacketLabel.leaf m ν)).domain r ∩
    ordinaryProjection ⁻¹' (V.coefficient sign ν).domain
  have hOopen : IsOpen O := IsOpen.inter
    ((V.raw sign (PacketLabel.leaf m ν)).domain_open r)
    ((V.coefficient sign ν).domain_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hinputO : (A.test i).input z ∈ O := ⟨hinputRaw, hinputCoeff⟩
  have heq : (V.raw sign (PacketLabel.leaf m ν)).value r =ᶠ[𝓝 ((A.test i).input z)]
      fun x => (V.coefficient sign ν).value (ordinaryProjection x) := by
    apply Filter.eventually_of_mem (hOopen.mem_nhds hinputO)
    intro x hx
    exact V.terminal_identity sign ν r x hx.1 hx.2
  have hjetEq := (complexIndependentJet_eventuallyEq heq word).self_of_nhds
  rw [(hlocal z ⟨hzU, hzDomain⟩).2 word, hjetEq]
  have hnorm := hM₀ ((A.test i).input z) hinputK
  have hle : max 1 ‖complexIndependentJet word
      (fun x => (V.coefficient sign ν).value (ordinaryProjection x)) ((A.test i).input z)‖ ≤
      max 1 M₀ := max_le_max le_rfl hnorm
  have hpos : 0 < max 1 ‖complexIndependentJet word
      (fun x => (V.coefficient sign ν).value (ordinaryProjection x)) ((A.test i).input z)‖ :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  unfold logPlusNorm
  exact le_trans (Real.log_le_log hpos hle) (le_max_right 0 _)

private theorem deriv_source_child_components
    {t : TransitionRequest m} {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms) :
    a ∈ T.atlas.tree.children t.sign t.band t.prefixValues ∨
      ∃ q ∈ bandsFrom p,
        a ∈ (rawProductTree T.atlas.tree (symAtlas T.atlas σ q).tree).children
          t.sign t.band t.prefixValues := by
  have hchild : a ∈ (derivAtlas T slot σ).tree.children t.sign t.band t.prefixValues :=
    ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).exact_terms a).mp ha |>.1
  rw [(derivAtlas_spec T slot σ).1] at hchild
  rcases hchild with htail | hproducts
  · exact Or.inl htail
  · rcases Set.mem_iUnion.mp hproducts with ⟨q, hproducts⟩
    rcases Set.mem_iUnion.mp hproducts with ⟨hq, hproduct⟩
    exact Or.inr ⟨q, hq, hproduct⟩

private theorem deriv_source_child_mem
    {t : TransitionRequest m} {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms) :
    a ∈ derivSourceChildren T.atlas (symAtlas T.atlas σ) p t := by
  have hcut := ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
    t.prefixValues t.budget).exact_terms a).mp ha |>.2
  rcases deriv_source_child_components T slot σ ha with htail | ⟨q, hq, hproduct⟩
  · apply Finset.mem_union_left
    let P := sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget
    exact (P.exact_terms a).mpr ⟨htail, hcut⟩
  · apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨q, hq, ?_⟩
    let P := sourcePrefixTruncation (rawProductTree T.atlas.tree
      (symAtlas T.atlas σ q).tree) t.sign t.band t.prefixValues t.budget
    exact (P.exact_terms a).mpr ⟨hproduct, hcut⟩

private theorem deriv_transition_childUse_mem
    {V : PacketAtlas Tag F n b} {t : TransitionRequest m} {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation V.tree t.sign t.band t.prefixValues t.budget).terms) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈ transitionChildUses V t := by
  unfold transitionChildUses
  exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩

private theorem deriv_tail_parent_label_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {u : TransitionRequest m} (hu : u ∈
      derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t) :
    (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  have hlabel : (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).labels := by
    unfold derivTailRequest
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    refine ⟨t, ht, List.mem_flatMap.mpr ⟨u, hu, List.mem_singleton_self _⟩⟩
  exact Finset.mem_union_left _ hlabel

private theorem deriv_tail_request_parent_label_mem (R : PacketRequest m n k b)
    {u : TransitionRequest m}
    (hu : u ∈ (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions) :
    (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  change u ∈ R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π) at hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
  exact deriv_tail_parent_label_mem T slot σ R ht hu

private theorem deriv_symbol_parent_label_mem (R : PacketRequest m n k b)
    (q : Fin m) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {u : TransitionRequest m} (hu : u ∈
      derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q t) :
    (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
  have hlabel : (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).labels := by
    unfold derivSymbolRequest
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    exact ⟨t, ht, List.mem_flatMap.mpr ⟨u, hu, List.mem_singleton_self _⟩⟩
  unfold requestedTailRequest
  exact Finset.mem_union_left _ hlabel

private theorem deriv_symbol_request_parent_label_mem (R : PacketRequest m n k b)
    (q : Fin m) {u : TransitionRequest m}
    (hu : u ∈ (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).transitions) :
    (u.sign, (⟨u.band.castSucc, u.prefixValues⟩ : PacketLabel m)) ∈
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
  change u ∈ R.transitions.flatMap
    (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q) at hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
  exact deriv_symbol_parent_label_mem T slot σ R q ht hu

private theorem deriv_tail_transition_childUse_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {u : TransitionRequest m} (hu : u ∈
      derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T.atlas.tree u.sign u.band
      u.prefixValues u.budget).terms) :
    (⟨u.sign, PacketLabel.child u.band u.prefixValues a, none, u.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  have hchild := deriv_transition_childUse_mem (V := T.atlas) ha
  unfold derivTailRequest
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨t, ht, List.mem_flatMap.mpr ⟨u, hu, hchild⟩⟩

private theorem deriv_tail_request_childUse_mem (R : PacketRequest m n k b)
    {u : TransitionRequest m}
    (hu : u ∈ (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T.atlas.tree u.sign u.band
      u.prefixValues u.budget).terms) :
    (⟨u.sign, PacketLabel.child u.band u.prefixValues a, none, u.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  change u ∈ R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π) at hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
  exact deriv_tail_transition_childUse_mem T slot σ R ht hu ha

private theorem deriv_symbol_transition_childUse_mem (R : PacketRequest m n k b)
    (q : Fin m) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {u : TransitionRequest m} (hu : u ∈
      derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q t) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree u.sign u.band
      u.prefixValues u.budget).terms) :
    (⟨u.sign, PacketLabel.child u.band u.prefixValues a, none, u.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).domainUses := by
  have hchild := deriv_transition_childUse_mem (V := symAtlas T.atlas σ q) ha
  change _ ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).domainUses
  unfold derivSymbolRequest
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨t, ht, List.mem_flatMap.mpr ⟨u, hu, hchild⟩⟩

private theorem deriv_symbol_request_childUse_mem (R : PacketRequest m n k b)
    (q : Fin m) {u : TransitionRequest m}
    (hu : u ∈ (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).transitions) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree u.sign u.band
      u.prefixValues u.budget).terms) :
    (⟨u.sign, PacketLabel.child u.band u.prefixValues a, none, u.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).domainUses := by
  change u ∈ R.transitions.flatMap
    (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q) at hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
  have h := deriv_symbol_transition_childUse_mem T slot σ R q ht hu ha
  change _ ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).domainUses at h
  exact h

private theorem deriv_output_childUse_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  have hsource := deriv_source_child_mem T slot σ ha
  have hchild : (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈ (derivSourceChildren T.atlas (symAtlas T.atlas σ) p t).toList.map
        (fun x => ⟨t.sign, PacketLabel.child t.band t.prefixValues x, none, t.band, .fringe⟩) := by
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr hsource, rfl⟩
  have hflat : (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈ (R.transitions.flatMap fun t' =>
        (derivSourceChildren T.atlas (symAtlas T.atlas σ) p t').toList.map
          (fun x => ⟨t'.sign, PacketLabel.child t'.band t'.prefixValues x,
            none, t'.band, .fringe⟩)) :=
    List.mem_flatMap.mpr ⟨t, ht, hchild⟩
  unfold derivTailRequest
  apply List.mem_append_right
  exact hflat

/-- Coverage of one evaluation at an admitted point. The request keeps
the owner and the region of each use, 03-separation.tex:91–147 and
04-calculus.tex:95–109,356–402. -/
private def DerivCoversAt {S W : PacketRequest m n k b}
    {U : PacketTest F n b W} {E : PacketEvaluation C U} {V : PacketAtlas Tag F n b}
    (L : TailEvalOn S V E) (z : ℂ) : Prop :=
  ∀ sign α, U.MainDemandAt S sign α z → z ∈ L.domain sign α

private theorem DerivCoversAt.parent {S W : PacketRequest m n k b}
    {U : PacketTest F n b W} {E : PacketEvaluation C U} {V : PacketAtlas Tag F n b}
    {L : TailEvalOn S V E} {z : ℂ} (cover : DerivCoversAt L z)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ S.labels)
    (hz : z ∈ (U.geometry.room sign j).fringe) : z ∈ L.domain sign ⟨j.castSucc, α⟩ :=
  cover sign _ (Or.inl ⟨j, α, rfl, h, BandRoom.fringe_subset_belowSide _ hz⟩)

private theorem DerivCoversAt.use {S W : PacketRequest m n k b}
    {U : PacketTest F n b W} {E : PacketEvaluation C U} {V : PacketAtlas Tag F n b}
    {L : TailEvalOn S V E} {z : ℂ} (cover : DerivCoversAt L z)
    (u : PacketDomainUse m) (hu : u ∈ S.domainUses) (hb : u.backgroundNode = none)
    (ho : u.Owned) (hz : z ∈ U.ownerRegion u.sign u.owner u.region) :
    z ∈ L.domain u.sign u.label :=
  cover u.sign _ (Or.inr ⟨u, hu, hb, rfl, rfl, ho, hz⟩)

private theorem deriv_eval_child_domain
    {S : PacketRequest m n k b} {W : PacketRequest m n k b}
    {T₀ : PacketTest F n b W}
    {E₀ : PacketEvaluation C T₀} {V : PacketAtlas Tag F n b}
    (L : TailEvalOn S V E₀) (sign : Bool) (band : Fin m)
    (pref : Space band.val) (a : ℝ) (z : ℂ)
    (hu : (⟨sign, PacketLabel.child band pref a, none, band, .fringe⟩ :
      PacketDomainUse m) ∈ S.domainUses)
    (pointCover : DerivCoversAt L z)
    (hz : z ∈ ((T₀.geometry.room sign band).fringe)) :
    z ∈ L.domain sign (PacketLabel.child band pref a) := by
  let u : PacketDomainUse m :=
    ⟨sign, PacketLabel.child band pref a, none, band, .fringe⟩
  exact pointCover.use u hu rfl
    (Or.inr (Or.inl ⟨by simp [u, PacketLabel.child, nextLevel], rfl⟩)) hz

private theorem deriv_underPrefix_parent_of_child
    {p₀ : Fin m} {π₀ : Space p₀.val} (band : Fin m)
    (pref : Space band.val) (a : ℝ) (hp : p₀.val ≤ band.val)
    (h : UnderPrefix p₀ π₀ (PacketLabel.child band pref a)) :
    UnderPrefix p₀ π₀ ⟨band.castSucc, pref⟩ := by
  rcases h with ⟨hleChild, hcoord⟩
  refine ⟨hp, ?_⟩
  intro l
  have hl : l.val < band.val := lt_of_lt_of_le l.isLt hp
  let i₁ : Fin (band.val + 1) := ⟨l.val, lt_of_lt_of_le l.isLt hleChild⟩
  let i₂ : Fin (band.val + 1) := (⟨l.val, hl⟩ : Fin band.val).castSucc
  have hi : i₁ = i₂ := by
    apply Fin.ext
    rfl
  have hcoordCast : (PacketLabel.child band pref a).2 i₂ = π₀ l :=
    (congrArg (fun i : Fin (band.val + 1) => (PacketLabel.child band pref a).2 i)
      hi.symm).trans (hcoord l)
  have hs : (PacketLabel.child band pref a).2 i₂ = pref ⟨l.val, hl⟩ := by
    simpa only [PacketLabel.child, i₂] using
      (Fin.snoc_castSucc (α := fun _ : Fin (band.val + 1) => ℝ)
        (x := a) (p := pref) (i := (⟨l.val, hl⟩ : Fin band.val)))
  change pref ⟨l.val, hl⟩ = π₀ l
  calc
    _ = (PacketLabel.child band pref a).2 i₂ := hs.symm
    _ = π₀ l := hcoordCast

private theorem deriv_tail_parent_transition_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩
    u ∈ (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions := by
  change (⟨t.sign, t.band, t.prefixValues,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
      t.sign t.band 0)⟩ : TransitionRequest m) ∈
    R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π)
  exact List.mem_flatMap.mpr ⟨t, ht, by simp [derivTailTransitions]⟩

private theorem deriv_symbol_parent_transition_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, 0,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩
    u ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R).transitions := by
  change (⟨t.sign, t.band, 0,
    lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ :
      TransitionRequest m) ∈
    R.transitions.flatMap (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π t.band)
  exact List.mem_flatMap.mpr ⟨t, ht, by simp [derivSymbolTransitions]⟩

private theorem deriv_tail_fiber_transition_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hq : q ∈ bandsFrom p) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩
    u ∈ (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions := by
  change (⟨t.sign, t.band, pr.1,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
      t.sign t.band pr.2)⟩ : TransitionRequest m) ∈
    R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π)
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  unfold derivTailTransitions
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hq, ?_⟩, ?_⟩
  · exact decide_eq_true hqj.le
  · apply List.mem_map.mpr
    refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
    simp [hpref, hsym]

private theorem deriv_symbol_fiber_transition_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hqj : q < t.band) (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
    u ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).transitions := by
  change (⟨t.sign, t.band, pr.2,
    lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ :
      TransitionRequest m) ∈
    R.transitions.flatMap (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q)
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  unfold derivSymbolTransitions
  simp only [if_neg (ne_of_lt hqj), if_pos hqj, List.nil_append]
  apply List.mem_map.mpr
  refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
  simp [hpref, hsym]

private theorem deriv_tail_fiber_transition_mem_of_prefix (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hq : q ∈ bandsFrom p) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩
    u ∈ (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions := by
  change (⟨t.sign, t.band, pr.1,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
      t.sign t.band pr.2)⟩ : TransitionRequest m) ∈
    R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π)
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  unfold derivTailTransitions
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hq, ?_⟩, ?_⟩
  · exact decide_eq_true hqj.le
  · apply List.mem_map.mpr
    refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
    simp [hpref]

private theorem deriv_tail_fiber_transition_mem_of_le (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hq : q ∈ bandsFrom p) (hqj : q ≤ t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩
    u ∈ (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions := by
  change (⟨t.sign, t.band, pr.1,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
      t.sign t.band pr.2)⟩ : TransitionRequest m) ∈
    R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π)
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  unfold derivTailTransitions
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨q, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hq, ?_⟩, ?_⟩
  · exact decide_eq_true hqj
  · apply List.mem_map.mpr
    refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
    simp [hpref]

private theorem deriv_symbol_fiber_transition_mem_of_prefix (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hqj : q < t.band) (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) :
    let u : TransitionRequest m :=
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
    u ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).transitions := by
  change (⟨t.sign, t.band, pr.2,
    lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ :
      TransitionRequest m) ∈
    R.transitions.flatMap (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q)
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  unfold derivSymbolTransitions
  simp only [if_neg (ne_of_lt hqj), if_pos hqj, List.nil_append]
  apply List.mem_map.mpr
  refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
  simp [hsym]

/-! ### Jet primitives (transport, sums, constants, folds) -/

private theorem dJet_transport {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (h ▸ E).jet word z = E.jet word z := by
  subst h
  rfl

private theorem dLift_transport {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (h ▸ E).lift = E.lift := by
  subst h
  rfl

private theorem dFn_jet_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (g.value r) x =
      complexIndependentJet word (g'.value (h ▸ r)) x := by
  subst h
  rfl

private theorem dFn_domain_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) (x : ComplexSpace d) :
    x ∈ g.domain r ↔ x ∈ g'.domain (h ▸ r) := by
  subst h
  rfl

private theorem dFn_tag_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) : g.tag r = g'.tag (h ▸ r) := by
  subst h
  rfl

private theorem dSameLift_jet_eq {d : ℕ} {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ input) (E₂ : LiftedEvaluation g D₂ input)
    (hlift : E₁.lift = E₂.lift) {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  obtain ⟨_, r₁, _, hz₁W, htag₁, hloc₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨_, r₂, _, hz₂W, htag₂, hloc₂⟩ := E₂.locally_represented z hz₂
  have h1 := (hloc₁ z ⟨hz₁W, hz₁⟩).2 word
  have h2 := (hloc₂ z ⟨hz₂W, hz₂⟩).2 word
  have hrep := representative_jet_eq g
      ⟨r₁, (hloc₁ z ⟨hz₁W, hz₁⟩).1, htag₁⟩
      ⟨r₂, (hloc₂ z ⟨hz₂W, hz₂⟩).1, htag₂.trans hlift.symm⟩ word
  exact h1.trans (hrep.trans h2.symm)

private theorem dAddJet_eq {d : ℕ} {F G : LiftedFunction Tag d} (r : AddRep F G)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}
    (hx : x ∈ (liftedAdd F G).domain r) :
    complexIndependentJet word ((liftedAdd F G).value r) x =
      complexIndependentJet word (F.value r.repF) x +
        complexIndependentJet word (G.value r.repG) x := by
  have hD : IsOpen ((liftedAdd F G).domain r) := (liftedAdd F G).domain_open r
  have hval : (liftedAdd F G).value r =
      fun y => F.value r.repF y + G.value r.repG y := rfl
  rw [hval]
  refine complexIndependentJet_add_all word (F.value r.repF) (G.value r.repG)
      ((liftedAdd F G).domain r) hD ?_ ?_ x hx
  · intro u y hy
    exact smooth_jets_differentiable (F.value r.repF) (F.domain r.repF)
      (F.domain_open r.repF) (F.smooth r.repF) u y hy.1
  · intro u y hy
    exact smooth_jets_differentiable (G.value r.repG) (G.domain r.repG)
      (G.domain_open r.repG) (G.smooth r.repG) u y hy.2

private theorem dConstJet_eq {d : ℕ} (c : ℂ) (r : Tag)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word ((liftedConstant Tag d c).value r) x =
      if word = [] then c else 0 := by
  have hval : (liftedConstant Tag d c).value r = fun _ => c := rfl
  rw [hval]
  by_cases hw : word = []
  · subst hw
    rfl
  · rw [ite_eq_right hw]
    exact complexIndependentJet_const word c x hw

private theorem dConstMulJet_eq {d : ℕ} {g : LiftedFunction Tag d} (c : ℂ)
    (r : AddRep (liftedConstant Tag d c) g) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d}
    (hx : x ∈ (liftedMul (liftedConstant Tag d c) g).domain r) :
    complexIndependentJet word ((liftedMul (liftedConstant Tag d c) g).value r) x =
      c * complexIndependentJet word (g.value r.repG) x := by
  have hD : IsOpen ((liftedMul (liftedConstant Tag d c) g).domain r) :=
    (liftedMul (liftedConstant Tag d c) g).domain_open r
  have hval : (liftedMul (liftedConstant Tag d c) g).value r =
      fun y => c * g.value r.repG y := by
    funext y
    rfl
  rw [hval]
  refine complexIndependentJet_const_mul word c (g.value r.repG)
      ((liftedMul (liftedConstant Tag d c) g).domain r) hD ?_ ?_ x hx
  · intro u y hy
    exact smooth_jets_differentiable (fun y => c * g.value r.repG y) (g.domain r.repG)
      (g.domain_open r.repG)
      ((contDiffOn_const (c := c)).mul (g.smooth r.repG)) u y hy.2
  · intro u y hy
    exact smooth_jets_differentiable (g.value r.repG) (g.domain r.repG)
      (g.domain_open r.repG) (g.smooth r.repG) u y hy.2

private theorem dRawProductJet_eq
    {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val}
    (R : RawProductRepresentative A B sign d μ)
    (word : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) :
    complexIndependentJet word ((liftedRawProduct A B sign d μ).value R) x =
      ∑ p : RawProductIndex A B sign d μ,
        (((wordSplits word).map fun q =>
          complexIndependentJet q.1
              ((A.raw sign ⟨d, p.val.1⟩).value (R.left p)) x *
            complexIndependentJet q.2
              ((B.raw sign ⟨d, p.val.2⟩).value (R.right p)) x).sum) := by
  classical
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y
  have hval : (liftedRawProduct A B sign d μ).value R =
      fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hD : IsOpen R.domain := R.domain_open
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y := by
    intro p u y hy
    exact smooth_jets_differentiable _ _
      ((A.raw sign ⟨d, p.val.1⟩).domain_open (R.left p))
      ((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)) u y
      (((R.mem_domain y).mp hy p).1)
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y := by
    intro p u y hy
    exact smooth_jets_differentiable _ _
      ((B.raw sign ⟨d, p.val.2⟩).domain_open (R.right p))
      ((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)) u y
      (((R.mem_domain y).mp hy p).2)
  have hprod : ∀ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
      ∀ (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain →
        DifferentiableAt ℝ (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p _ u y hy
    exact smooth_jets_differentiable (fun z => F p z * G p z) R.domain hD
      ((((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
          (fun t ht => ((R.mem_domain t).mp ht p).1)).mul
        (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
          (fun t ht => ((R.mem_domain t).mp ht p).2))) u y hy
  rw [hval]
  have hsum := complexIndependentJet_finsum
      (Finset.univ : Finset (RawProductIndex A B sign d μ))
      (fun p y => F p y * G p y) R.domain hD hprod word x hx
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro p _
  exact complexIndependentJet_mul_all_explicit word (F p) (G p) R.domain hD
    (fun u y hy => hFdiff p u y hy) (fun u y hy => hGdiff p u y hy) x hx

private theorem dIndepJet_const {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun _ => (0 : ℂ)) x = 0 := by
  by_cases hw : word = []
  · subst hw
    rfl
  · exact complexIndependentJet_const word 0 x hw

private theorem dMul_zero_left {d : ℕ}
    (G : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (fun y => (0 : ℂ) * G y) x = 0 := by
  have hfun : (fun y => (0 : ℂ) * G y) = fun _ => (0 : ℂ) := by
    funext y
    rw [zero_mul]
  rw [hfun]
  exact dIndepJet_const word x

private theorem dMul_zero_right {d : ℕ}
    (G : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (fun y => G y * (0 : ℂ)) x = 0 := by
  have hfun : (fun y => G y * (0 : ℂ)) = fun _ => (0 : ℂ) := by
    funext y
    rw [mul_zero]
  rw [hfun]
  exact dIndepJet_const word x

private theorem dMap_sum_zero {α : Type} (l : List α) (f : α → ℂ)
    (hf : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hf a List.mem_cons_self,
        ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), zero_add]

private def dFoldContrib {d : ℕ} (P : Fin m → LiftedFunction Tag d) :
    ∀ qs : List (Fin m),
      (qs.foldr (fun q acc => liftedAdd (P q) acc)
        (liftedConstant Tag d 0)).Representative →
      List (ComplexDerivativeSlot d) → ComplexSpace d → ℂ
  | [], r, word, x =>
      complexIndependentJet word ((liftedConstant Tag d 0).value r) x
  | q :: qs, r, word, x =>
      complexIndependentJet word ((P q).value r.repF) x + dFoldContrib P qs r.repG word x

private theorem dFoldJet_eq {d : ℕ} (P : Fin m → LiftedFunction Tag d)
    (qs : List (Fin m))
    (r : (qs.foldr (fun q acc => liftedAdd (P q) acc)
      (liftedConstant Tag d 0)).Representative)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}
    (hx : x ∈ (qs.foldr (fun q acc => liftedAdd (P q) acc)
      (liftedConstant Tag d 0)).domain r) :
    complexIndependentJet word
        ((qs.foldr (fun q acc => liftedAdd (P q) acc)
          (liftedConstant Tag d 0)).value r) x =
      dFoldContrib P qs r word x := by
  induction qs generalizing x with
  | nil =>
      rfl
  | cons q qs ih =>
      have hsplit := dAddJet_eq r word hx
      have htail := ih r.repG hx.2
      calc
        complexIndependentJet word ((liftedAdd (P q)
            (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0))).value r) x
          = complexIndependentJet word ((P q).value r.repF) x +
              complexIndependentJet word
                ((qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)).value
                  r.repG) x := hsplit
        _ = complexIndependentJet word ((P q).value r.repF) x +
              dFoldContrib P qs r.repG word x :=
            congrArg (fun t => complexIndependentJet word ((P q).value r.repF) x + t) htail

private theorem dJet_absent {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ rawProductChildren A.tree B.tree sign j α)
    (R : (liftedRawProduct A B sign (PacketLabel.child j α a).1 (Fin.snoc α a)).Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word
      ((liftedRawProduct A B sign (PacketLabel.child j α a).1 (Fin.snoc α a)).value R) x = 0 := by
  have hval : ∀ y : ComplexSpace (n + k),
      (liftedRawProduct A B sign (PacketLabel.child j α a).1
        (Fin.snoc α a)).value R y = 0 := fun y =>
    liftedRawProduct_absent A B sign j α a ha R y
  have hfun : (liftedRawProduct A B sign (PacketLabel.child j α a).1
      (Fin.snoc α a)).value R = fun _ => (0 : ℂ) := by
    funext y
    exact hval y
  rw [hfun]
  exact dIndepJet_const word x

/-! ### Level lifts and the derivative jet identity -/

private def dLevelLift {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool)
    (d : Fin (m + 1)) : Tag :=
  if h : (d : ℕ) < m then E.lift sign ⟨d, h⟩ else E.terminalLift sign

private theorem dLevelLift_castSucc {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) :
    dLevelLift E sign j.castSucc = E.lift sign j := by
  unfold dLevelLift
  rw [dif_pos (show (j.castSucc : ℕ) < m by simpa using j.isLt)]
  rfl

private theorem dLevelLift_last {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) :
    dLevelLift E sign (Fin.last m) = E.terminalLift sign := by
  unfold dLevelLift
  rw [dif_neg (by simp)]

private theorem dTail_raw_lift {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E) (sign : Bool) (d : Fin (m + 1))
    (μ : Space d.val) : (L.raw sign ⟨d, μ⟩).lift = dLevelLift E sign d := by
  classical
  rcases Fin.eq_castSucc_or_eq_last d with ⟨j, rfl⟩ | rfl
  · rw [dLevelLift_castSucc]
    exact L.lift sign j μ
  · rw [dLevelLift_last]
    exact L.terminal_lift sign μ

private theorem dSlotJet_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E) (L' : TailEvalOn S (derivAtlas T slot σ) E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hzL : z ∈ L.domain sign ⟨d, μ⟩)
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hlevel : d.val ≤ p.val)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z =
      (L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z := by
  let label : PacketLabel m := ⟨d, μ⟩
  -- At a reachable prefix the guard of `derivSlotTerm` holds, so at levels `≤ p` the derivative
  -- raw is the slot jet of the tail raw.
  have hterm : derivSlotTerm T.atlas slot sign label =
      liftedIndependentJet (T.atlas.raw sign label) [slot] := by
    unfold derivSlotTerm
    exact ite_eq_left hreach
  have hslot : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign label =
      liftedIndependentJet (T.atlas.raw sign label) [slot] := by
    unfold derivRaw
    rw [ite_eq_left (show label.1.val ≤ p.val from hlevel)]
    exact hterm
  have hraw := (derivAtlas_spec T slot σ).2.2.2 sign label
  have hfun := hraw.trans hslot
  let Ev := hfun ▸ (L'.raw sign label)
  have hEvjet : Ev.jet word z = (L'.raw sign label).jet word z :=
    dJet_transport hfun (L'.raw sign label) word z
  have hEvlift : Ev.lift = (L'.raw sign label).lift :=
    dLift_transport hfun (L'.raw sign label)
  let slotE := liftedJetEvaluation (L.raw sign label) [slot]
  have hlift : Ev.lift = slotE.lift := by
    calc Ev.lift = (L'.raw sign label).lift := hEvlift
      _ = dLevelLift E sign d := dTail_raw_lift L' sign d μ
      _ = (L.raw sign label).lift := (dTail_raw_lift L sign d μ).symm
      _ = slotE.lift := (liftedJetEvaluation_lift (L.raw sign label) [slot]).symm
  have hjet := dSameLift_jet_eq Ev slotE hlift hz' hzL word
  have hslotjet := liftedJetEvaluation_jet (L.raw sign label) word [slot] z
  exact hEvjet.symm.trans (hjet.trans hslotjet)

private theorem dTailRep_jet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} (L : TailEvalOn S₁ T.atlas E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {z : ℂ}
    (hz : z ∈ L.domain sign ⟨d, μ⟩)
    (r : RepresentativeAt (T.atlas.raw sign ⟨d, μ⟩)
      (L.raw sign ⟨d, μ⟩).lift ((A.test a).input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (L.raw sign ⟨d, μ⟩).jet word z =
      complexIndependentJet word
        ((T.atlas.raw sign ⟨d, μ⟩).value r.representative)
        ((A.test a).input z) :=
  evaluation_jet_at_representative (L.raw sign ⟨d, μ⟩) hz r word

private def dBandsAt (x : PacketLabel m) : List (Fin m) :=
  (bandsFrom p).toList.filter fun q => q.val < x.1.val

private theorem dMem_bandsAt {x : PacketLabel m} {q : Fin m}
    (hq : q ∈ dBandsAt (p := p) x) : p ≤ q ∧ q.val < x.1.val := by
  unfold dBandsAt at hq
  rw [List.mem_filter] at hq
  obtain ⟨hmem, hlt⟩ := hq
  rw [Finset.mem_toList] at hmem
  have hband : p ≤ q := by
    simpa only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  exact ⟨hband, of_decide_eq_true hlt⟩

private theorem dBandsAt_empty {x : PacketLabel m} (h : x.1.val ≤ p.val) :
    dBandsAt (p := p) x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hpq, hlt⟩ := dMem_bandsAt hq
  exact lt_irrefl q.val (lt_of_lt_of_le hlt (le_trans h (Fin.le_def.mp hpq)))

private def dPiece (sign : Bool) (label : PacketLabel m) (q : Fin m) :
    LiftedFunction Tag (n + k) :=
  liftedRawProduct (weightFamily T.atlas p π q)
    (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign label.1 label.2

private def dFoldAt (sign : Bool) (x : PacketLabel m) :
    LiftedFunction Tag (n + k) :=
  (dBandsAt (p := p) x).foldr
    (fun q acc => liftedAdd (dPiece T slot σ sign x q) acc)
    (liftedConstant Tag (n + k) 0)

private theorem dHighJet_fold {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E) (L' : TailEvalOn S (derivAtlas T slot σ) E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hzL : z ∈ L.domain sign ⟨d, μ⟩)
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hlevel : ¬ d.val ≤ p.val)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    ∃ r : (dFoldAt T slot σ sign ⟨d, μ⟩).Representative,
      (A.test a).input z ∈ (dFoldAt T slot σ sign ⟨d, μ⟩).domain r ∧
      (dFoldAt T slot σ sign ⟨d, μ⟩).tag r = dLevelLift E sign d ∧
      (L'.raw sign ⟨d, μ⟩).jet word z =
        (L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z +
          dFoldContrib (dPiece T slot σ sign ⟨d, μ⟩) (dBandsAt (p := p) ⟨d, μ⟩) r word
            ((A.test a).input z) := by
  classical
  let label : PacketLabel m := ⟨d, μ⟩
  have hraw := (derivAtlas_spec T slot σ).2.2.2 sign label
  have hnot : ¬ label.1.val ≤ p.val := hlevel
  have hhigh : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign label =
      liftedAdd (liftedIndependentJet (T.atlas.raw sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label) := by
    unfold derivRaw
    rw [ite_eq_right hnot]
    unfold derivSlotTerm
    rw [if_pos hreach]
  have hfun := hraw.trans hhigh
  let Ev := hfun ▸ (L'.raw sign label)
  have hEvjet : Ev.jet word z = (L'.raw sign label).jet word z :=
    dJet_transport hfun (L'.raw sign label) word z
  have hEvlift : Ev.lift = (L'.raw sign label).lift :=
    dLift_transport hfun (L'.raw sign label)
  obtain ⟨Wset, r, hW, hzW, htag, hlocal⟩ := Ev.locally_represented z hz'
  have hin : (A.test a).input z ∈
      (liftedAdd (liftedIndependentJet (T.atlas.raw sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label)).domain r :=
    (hlocal z ⟨hzW, hz'⟩).1
  have hjetR := (hlocal z ⟨hzW, hz'⟩).2 word
  have hsplit := dAddJet_eq r word hin
  have happ := congrFun (independentJet_append word [slot]
      ((T.atlas.raw sign label).value r.repF)) ((A.test a).input z)
  have hslotFun : (liftedIndependentJet (T.atlas.raw sign label) [slot]).value r.repF =
      complexIndependentJet [slot] ((T.atlas.raw sign label).value r.repF) := rfl
  have htagF : (T.atlas.raw sign label).tag r.repF = (L.raw sign label).lift := by
    calc (T.atlas.raw sign label).tag r.repF
        = (liftedIndependentJet (T.atlas.raw sign label) [slot]).tag r.repF := rfl
      _ = r.lift := r.coherentF
      _ = Ev.lift := htag
      _ = (L'.raw sign label).lift := hEvlift
      _ = dLevelLift E sign d := dTail_raw_lift L' sign d μ
      _ = (L.raw sign label).lift := (dTail_raw_lift L sign d μ).symm
  let rAt : RepresentativeAt (T.atlas.raw sign label) (L.raw sign label).lift
      ((A.test a).input z) := ⟨r.repF, hin.1, htagF⟩
  have htail := (dTailRep_jet T L hzL rAt (word ++ [slot])).symm
  have hslot : complexIndependentJet word
      ((liftedIndependentJet (T.atlas.raw sign label) [slot]).value r.repF)
      ((A.test a).input z) =
      (L.raw sign label).jet (word ++ [slot]) z := by
    rw [hslotFun, happ]
    exact htail
  have hfold := dFoldJet_eq (dPiece T slot σ sign label) (dBandsAt (p := p) ⟨d, μ⟩) r.repG word (by
    dsimp only [mixedRaw, dFoldAt, dBandsAt, dPiece]
    exact hin.2)
  have htagG : (dFoldAt T slot σ sign ⟨d, μ⟩).tag r.repG = dLevelLift E sign d := by
    calc (dFoldAt T slot σ sign ⟨d, μ⟩).tag r.repG
        = r.lift := by
          dsimp only [dFoldAt, dBandsAt, dPiece, mixedRaw]
          exact r.coherentG
      _ = Ev.lift := htag
      _ = (L'.raw sign label).lift := hEvlift
      _ = dLevelLift E sign d := dTail_raw_lift L' sign d μ
  refine ⟨r.repG, ?_, htagG, ?_⟩
  · dsimp only [dFoldAt, dBandsAt, dPiece, mixedRaw]
    exact hin.2
  calc (L'.raw sign label).jet word z
      = Ev.jet word z := hEvjet.symm
    _ = complexIndependentJet word
          ((liftedAdd (liftedIndependentJet (T.atlas.raw sign label) [slot])
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label)).value r)
          ((A.test a).input z) := hjetR
    _ = complexIndependentJet word
          ((liftedIndependentJet (T.atlas.raw sign label) [slot]).value r.repF)
          ((A.test a).input z) +
        complexIndependentJet word
          ((mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label).value r.repG)
          ((A.test a).input z) := hsplit
    _ = (L.raw sign label).jet (word ++ [slot]) z +
        dFoldContrib (dPiece T slot σ sign ⟨d, μ⟩)
          (dBandsAt (p := p) ⟨d, μ⟩) r.repG word ((A.test a).input z) := by
          rw [hslot]
          apply congrArg (fun t : ℂ => (L.raw sign label).jet (word ++ [slot]) z + t)
          simpa only [mixedRaw, dBandsAt, dPiece] using hfold

private theorem dWeightLive_jet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} (L : TailEvalOn S₁ T.atlas E)
    {sign : Bool} {d : Fin (m + 1)} {q : Fin m} {μ : Space d.val}
    (hql : q.val < d.val) (hU : UnderPrefix p π ⟨d, μ⟩)
    {z : ℂ} (hz : z ∈ L.domain sign ⟨d, μ⟩)
    (r : ((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).Representative)
    (htag : ((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).tag r =
      (L.raw sign ⟨d, μ⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hx : (A.test a).input z ∈
      ((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).domain r) :
    complexIndependentJet word
        (((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).value r)
        ((A.test a).input z) =
      ((μ ⟨q.val, hql⟩ : ℝ) : ℂ) *
        (L.raw sign ⟨d, μ⟩).jet word z := by
  classical
  let lab : PacketLabel m := ⟨d, μ⟩
  let c : ℂ := ((μ ⟨q.val, hql⟩ : ℝ) : ℂ)
  have hcond : q.val < lab.1.val ∧ UnderPrefix p π lab := ⟨hql, hU⟩
  have hraw0 : (weightFamily T.atlas p π q).raw sign lab =
      liftedMul (liftedConstant Tag (n + k) ((lab.2 ⟨q.val, hcond.1⟩ : ℝ) : ℂ))
        (T.atlas.raw sign lab) := by
    simp only [weightFamily, dite_eq_left hcond]
  have hc : ((lab.2 ⟨q.val, hcond.1⟩ : ℝ) : ℂ) = c := by
    unfold c lab
    rfl
  have hraw : (weightFamily T.atlas p π q).raw sign lab =
      liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab) := by
    rw [← hc]
    exact hraw0
  let r' : (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).Representative :=
    hraw ▸ r
  have hx' : (A.test a).input z ∈
      (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).domain r' :=
    (dFn_domain_cast hraw r ((A.test a).input z)).mp hx
  have hjet0 := dFn_jet_cast hraw r word ((A.test a).input z)
  have hmul := dConstMulJet_eq c r' word hx'
  have htag' : (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).tag r' =
      (L.raw sign lab).lift := (dFn_tag_cast hraw r).symm.trans htag
  have htagG : (T.atlas.raw sign lab).tag r'.repG = (L.raw sign lab).lift := by
    calc (T.atlas.raw sign lab).tag r'.repG
        = r'.lift := r'.coherentG
      _ = (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).tag r' := rfl
      _ = (L.raw sign lab).lift := htag'
  have hinG : (A.test a).input z ∈ (T.atlas.raw sign lab).domain r'.repG := hx'.2
  let rAt : RepresentativeAt (T.atlas.raw sign lab) (L.raw sign lab).lift
      ((A.test a).input z) := ⟨r'.repG, hinG, htagG⟩
  have htail := evaluation_jet_at_representative (L.raw sign lab) hz rAt word
  calc complexIndependentJet word
        (((weightFamily T.atlas p π q).raw sign lab).value r) ((A.test a).input z)
      = complexIndependentJet word
          ((liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).value r')
          ((A.test a).input z) := hjet0
    _ = c * complexIndependentJet word ((T.atlas.raw sign lab).value r'.repG)
          ((A.test a).input z) := hmul
    _ = c * (L.raw sign lab).jet word z := congrArg (fun t => c * t) htail.symm

private theorem dPrefixLive_jet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    (q : Fin m) (hq : p ≤ q) {S₂ : PacketRequest m n k b}
    (Ls : TailEvalOn S₂ (σ q hq).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {ν : Space d.val}
    (hU : UnderPrefix q 0 ⟨d, ν⟩)
    {z : ℂ} (hz : z ∈ Ls.domain sign ⟨d, ν⟩)
    (r : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).Representative)
    (htag : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).tag r =
      (Ls.raw sign ⟨d, ν⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hx : (A.test a).input z ∈
      ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).domain r) :
    complexIndependentJet word
        (((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).value r)
        ((A.test a).input z) =
      (Ls.raw sign ⟨d, ν⟩).jet word z := by
  classical
  let lab : PacketLabel m := ⟨d, ν⟩
  have hsym : symAtlas T.atlas σ q = (σ q hq).atlas := by
    unfold symAtlas
    rw [dite_eq_left hq]
  have hraw : (prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab =
      ((σ q hq).atlas).raw sign lab := by
    simp only [prefixFamily, hsym]
    exact ite_eq_left hU
  let r' : (((σ q hq).atlas).raw sign lab).Representative := hraw ▸ r
  have hx' : (A.test a).input z ∈ (((σ q hq).atlas).raw sign lab).domain r' :=
    (dFn_domain_cast hraw r ((A.test a).input z)).mp hx
  have htag' : (((σ q hq).atlas).raw sign lab).tag r' = (Ls.raw sign lab).lift :=
    (dFn_tag_cast hraw r).symm.trans htag
  let rAt : RepresentativeAt (((σ q hq).atlas).raw sign lab) (Ls.raw sign lab).lift
      ((A.test a).input z) := ⟨r', hx', htag'⟩
  calc complexIndependentJet word
        (((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab).value r)
        ((A.test a).input z)
      = complexIndependentJet word ((((σ q hq).atlas).raw sign lab).value r')
          ((A.test a).input z) := dFn_jet_cast hraw r word ((A.test a).input z)
    _ = (Ls.raw sign lab).jet word z :=
        (evaluation_jet_at_representative (Ls.raw sign lab) hz rAt word).symm

private theorem dWeightDead_jet {q : Fin m} {sign : Bool} {lab : PacketLabel m}
    (hdead : ¬ (q.val < lab.1.val ∧ UnderPrefix p π lab))
    (r : ((weightFamily T.atlas p π q).raw sign lab).Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word
        (((weightFamily T.atlas p π q).raw sign lab).value r) x = 0 := by
  classical
  have hraw : (weightFamily T.atlas p π q).raw sign lab = liftedConstant Tag (n + k) 0 := by
    simp only [weightFamily, dite_eq_right hdead]
  rw [dFn_jet_cast hraw r word x]
  exact dIndepJet_const word x

private theorem dPrefixDead_jet {q : Fin m} {sign : Bool} {lab : PacketLabel m}
    (hdead : ¬ UnderPrefix q 0 lab)
    (r : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab).Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word
        (((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab).value r) x = 0 := by
  classical
  have hraw : (prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab =
      liftedConstant Tag (n + k) 0 := by
    simp only [prefixFamily, ite_eq_right hdead]
  rw [dFn_jet_cast hraw r word x]
  exact dIndepJet_const word x

open Classical

private def dPairLeibnizAt {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {q : Fin m} (hq : p ≤ q) (hql : q.val < d.val)
    (left right : Space d.val) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if UnderPrefix p π ⟨d, left⟩ ∧ UnderPrefix q 0 ⟨d, right⟩ then
    ((wordSplits word).map fun s =>
      (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
          (L.raw sign ⟨d, left⟩).jet s.1 z) *
        ((Ls q hq).raw sign ⟨d, right⟩).jet s.2 z).sum
  else 0

private def dBandJetAt {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (q : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if hq : p ≤ q then
    if hql : q.val < d.val then
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
        dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z
    else 0
  else 0

private theorem dRawProduct_jet_formula {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {q : Fin m}
    (hq : p ≤ q) (hql : q.val < d.val)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (R : RawProductRepresentative (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)
    (hx : (A.test a).input z ∈ R.domain) (hlift : R.lift = dLevelLift E sign d) :
    complexIndependentJet word
        ((liftedRawProduct (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ).value R)
        ((A.test a).input z) =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
        dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z := by
  classical
  have hjet := dRawProductJet_eq R word hx
  refine hjet.trans (Finset.sum_congr rfl ?_)
  intro idx _
  let x := (A.test a).input z
  let lab : PacketLabel m := ⟨d, μ⟩
  by_cases hboth : UnderPrefix p π ⟨d, idx.val.1⟩ ∧
      UnderPrefix q 0 ⟨d, idx.val.2⟩
  · have hU1 : UnderPrefix p π ⟨d, idx.val.1⟩ := hboth.1
    have hU2 : UnderPrefix q 0 ⟨d, idx.val.2⟩ := hboth.2
    have hmem : idx.val ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign
        d μ := idx.property
    have hdoms := (hL.1 sign lab z hz').2 q hq hql idx.val hmem hU1 hU2
    have htagW : ((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).tag
        (R.left idx) = (L.raw sign ⟨d, idx.val.1⟩).lift := by
      calc ((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).tag (R.left idx)
          = R.lift := R.left_lift idx
        _ = dLevelLift E sign d := hlift
        _ = (L.raw sign ⟨d, idx.val.1⟩).lift := (dTail_raw_lift L sign d idx.val.1).symm
    have htagP : ((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
        ⟨d, idx.val.2⟩).tag (R.right idx) =
        ((Ls q hq).raw sign ⟨d, idx.val.2⟩).lift := by
      calc ((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
            ⟨d, idx.val.2⟩).tag (R.right idx)
          = R.lift := R.right_lift idx
        _ = dLevelLift E sign d := hlift
        _ = ((Ls q hq).raw sign ⟨d, idx.val.2⟩).lift :=
            (dTail_raw_lift (Ls q hq) sign d idx.val.2).symm
    have hxW : x ∈ ((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).domain
        (R.left idx) := ((R.mem_domain x).mp hx idx).1
    have hxP : x ∈ ((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
        ⟨d, idx.val.2⟩).domain (R.right idx) := ((R.mem_domain x).mp hx idx).2
    have hmap : (wordSplits word).map (fun s =>
          complexIndependentJet s.1
            (((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).value
              (R.left idx)) x *
          complexIndependentJet s.2
            (((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
              ⟨d, idx.val.2⟩).value (R.right idx)) x) =
        (wordSplits word).map (fun s =>
          (((idx.val.1 ⟨q.val, hql⟩ : ℝ) : ℂ) *
              (L.raw sign ⟨d, idx.val.1⟩).jet s.1 z) *
            ((Ls q hq).raw sign ⟨d, idx.val.2⟩).jet s.2 z) := by
      refine List.map_congr_left ?_
      intro s _
      rw [dWeightLive_jet T L hql hU1 hdoms.1 (R.left idx) htagW s.1 hxW,
        dPrefixLive_jet T slot σ q hq (Ls q hq) hU2 hdoms.2 (R.right idx) htagP s.2 hxP]
    rw [hmap]
    exact (ite_eq_left hboth).symm
  · have hdead : (wordSplits word).map (fun s =>
        complexIndependentJet s.1
          (((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).value
            (R.left idx)) x *
        complexIndependentJet s.2
          (((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
            ⟨d, idx.val.2⟩).value (R.right idx)) x) =
        (wordSplits word).map (fun _ => (0 : ℂ)) := by
      refine List.map_congr_left ?_
      intro s _
      rcases not_and_or.mp hboth with hdeadL | hdeadR
      · have hnot : ¬ (q.val < (⟨d, idx.val.1⟩ : PacketLabel m).1.val ∧
            UnderPrefix p π ⟨d, idx.val.1⟩) := by
          intro h
          exact hdeadL h.2
        rw [dWeightDead_jet T hnot (R.left idx) s.1 x, zero_mul]
      · rw [dPrefixDead_jet T slot σ hdeadR (R.right idx) s.2 x, mul_zero]
    rw [hdead, dMap_sum_zero (wordSplits word) (fun _ => (0 : ℂ)) (fun _ _ => rfl)]
    exact (ite_eq_right hboth).symm

private theorem dFold_band_sum {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (qs : List (Fin m)) (hqs : ∀ q ∈ qs, p ≤ q ∧ q.val < d.val)
    (r : (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ sign ⟨d, μ⟩ q) acc)
      (liftedConstant Tag (n + k) 0)).Representative)
    (htag : (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ sign ⟨d, μ⟩ q) acc)
      (liftedConstant Tag (n + k) 0)).tag r = dLevelLift E sign d)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hx : (A.test a).input z ∈
      (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ sign ⟨d, μ⟩ q) acc)
        (liftedConstant Tag (n + k) 0)).domain r) :
    dFoldContrib (dPiece T slot σ sign ⟨d, μ⟩) qs r word ((A.test a).input z) =
      (qs.map fun q => dBandJetAt T slot σ L Ls sign d μ q word z).sum := by
  classical
  induction qs generalizing z with
  | nil =>
      simp only [dFoldContrib, List.map_nil, List.sum_nil, liftedConstant]
      exact dIndepJet_const word ((A.test a).input z)
  | cons q qs ih =>
      have hq1 := hqs q List.mem_cons_self
      have htail : ∀ q' ∈ qs, p ≤ q' ∧ q'.val < d.val :=
        fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
      have hpiece := dRawProduct_jet_formula T slot σ L Ls L' hL hq1.1 hq1.2 word hz'
        r.repF hx.1 (by
          calc r.repF.lift
              = (dPiece T slot σ sign ⟨d, μ⟩ q).tag r.repF := rfl
            _ = r.lift := r.coherentF
            _ = dLevelLift E sign d := htag)
      have hrest := ih htail r.repG (by
        calc (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ sign ⟨d, μ⟩ q) acc)
              (liftedConstant Tag (n + k) 0)).tag r.repG
            = r.lift := r.coherentG
          _ = dLevelLift E sign d := htag) hz' hx.2
      have hband : dBandJetAt T slot σ L Ls sign d μ q word z =
          ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
              (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
            dPairLeibnizAt T slot σ (sign := sign) L Ls hq1.1 hq1.2 idx.val.1 idx.val.2 word z := by
        unfold dBandJetAt
        rw [dite_eq_left hq1.1, dite_eq_left hq1.2]
      have hpiece' : complexIndependentJet word
          ((dPiece T slot σ sign ⟨d, μ⟩ q).value r.repF)
          ((A.test a).input z) =
          ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
              (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
            dPairLeibnizAt T slot σ (sign := sign) L Ls hq1.1 hq1.2 idx.val.1 idx.val.2 word z := by
        simpa only [dPiece] using hpiece
      have hsplit : dFoldContrib (dPiece T slot σ sign ⟨d, μ⟩) (q :: qs) r word
          ((A.test a).input z) =
          complexIndependentJet word
            ((dPiece T slot σ sign ⟨d, μ⟩ q).value r.repF)
            ((A.test a).input z) +
          dFoldContrib (dPiece T slot σ sign ⟨d, μ⟩) qs r.repG word
            ((A.test a).input z) := by
        dsimp only [dFoldContrib]
      rw [hsplit, hpiece', hrest]
      simp only [List.map_cons, List.sum_cons, hband]

private theorem dDerivJetAt_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z =
      (L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z +
        ((dBandsAt (p := p) ⟨d, μ⟩).map fun q =>
          dBandJetAt T slot σ L Ls sign d μ q word z).sum := by
  classical
  have hLdom : z ∈ L.domain sign ⟨d, μ⟩ :=
    (hL.1 sign ⟨d, μ⟩ z hz').1
  by_cases hlevel : d.val ≤ p.val
  · rw [dBandsAt_empty hlevel]
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact dSlotJet_eq T slot σ L L' word hLdom hz' hlevel hreach
  · obtain ⟨r, hx, htag, hfold⟩ := dHighJet_fold T slot σ L L' word hLdom hz' hlevel hreach
    have hsum := dFold_band_sum T slot σ L Ls L' hL (dBandsAt (p := p) ⟨d, μ⟩)
      (fun q hq => dMem_bandsAt hq) r htag word hz' hx
    rw [hfold, hsum]

private theorem deriv_tail_parent_slot_remainder_bound
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ a, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E a)}
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) :
    ‖tr.remainder i (word ++ [slot]) z‖ ≤ K * Real.exp
      (-lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
        t.sign t.band 0) * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hword' : word ++ [slot] ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).derivatives := by
    change word ++ [slot] ∈ slotWords slot R.derivatives
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨word, hword, rfl⟩
  exact tr.estimate i (word ++ [slot]) hword' z
    ⟨(A.test i).mem_ownerRegion_onTail (L i).room t.sign t.band .fringe bandStart hz,
      bandStart.le, hH⟩

private theorem deriv_reachableRawPrefix_snoc_iff_local
    (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m) :
    reachableRawPrefix T sign hd (Fin.snoc α c) ↔
      reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α ∧ c ∈ T.children sign j α := by
  constructor
  · intro h
    have hinit := reachableRawPrefix_init T sign h
    have hlast := reachableRawPrefix_last T sign h
    rw [Fin.init_snoc, Fin.snoc_last] at hlast
    rw [Fin.init_snoc] at hinit
    exact ⟨hinit, hlast⟩
  · rintro ⟨hα, hc⟩ i
    refine Fin.lastCases ?_ ?_ i
    · change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈
        T.children sign j (Fin.init (Fin.snoc α c : Space (j.val + 1)))
      simpa only [Fin.snoc_last, Fin.init_snoc] using hc
    · intro i₀
      change (Fin.snoc α c : Space (j.val + 1)) i₀.castSucc ∈
        T.children sign ⟨i₀.val, lt_of_lt_of_le i₀.castSucc.isLt hd⟩
          (fun l : Fin i₀.val => Fin.init (Fin.snoc α c : Space (j.val + 1))
            ⟨l.val, lt_trans l.isLt i₀.isLt⟩)
      simpa only [Fin.snoc_castSucc, Fin.init_snoc] using hα i₀

private theorem deriv_rawPrefixProductFiber_snoc_iff_local
    (T U : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m)
    (p₁ p₂ : Space j.val) (c₁ c₂ : ℝ) :
    (Fin.snoc p₁ c₁, Fin.snoc p₂ c₂) ∈
        rawPrefixProductFiber T U sign hd (Fin.snoc α c) ↔
      (p₁, p₂) ∈ rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) α ∧
        c₁ ∈ T.children sign j p₁ ∧ c₂ ∈ U.children sign j p₂ ∧ c₁ + c₂ = c := by
  constructor
  · rintro ⟨h₁, h₂, hsum⟩
    obtain ⟨h₁', hc₁⟩ :=
      (deriv_reachableRawPrefix_snoc_iff_local T sign j p₁ c₁ hd).mp h₁
    obtain ⟨h₂', hc₂⟩ :=
      (deriv_reachableRawPrefix_snoc_iff_local U sign j p₂ c₂ hd).mp h₂
    have hsumPrefix : p₁ + p₂ = α := by
      funext i
      have hi := congrFun hsum i.castSucc
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi
    have hsumLast : c₁ + c₂ = c := by
      have hl := congrFun hsum (Fin.last j.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using hl
    exact ⟨⟨h₁', h₂', hsumPrefix⟩, hc₁, hc₂, hsumLast⟩
  · rintro ⟨⟨h₁, h₂, hsumPrefix⟩, hc₁, hc₂, hsumLast⟩
    refine ⟨(deriv_reachableRawPrefix_snoc_iff_local T sign j p₁ c₁ hd).mpr
        ⟨h₁, hc₁⟩,
      (deriv_reachableRawPrefix_snoc_iff_local U sign j p₂ c₂ hd).mpr
        ⟨h₂, hc₂⟩, ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Pi.add_apply, Fin.snoc_last, hsumLast]
    · intro i₀
      have hi := congrFun hsumPrefix i₀
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi

private theorem deriv_rawProduct_source_children_coverage_local
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M c : ℝ)
    (hc : c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree)
      sign j α M).terms)
    (u : RawProductIndex A B sign j.succ (Fin.snoc α c)) :
    (Fin.init u.val.1, Fin.init u.val.2) ∈ rawProductFiberFinset A B sign j.castSucc α ∧
      u.val.1 (Fin.last j.val) ∈
        (sourcePrefixTruncation A.tree sign j (Fin.init u.val.1)
          (max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1)).terms ∧
      u.val.2 (Fin.last j.val) ∈
        (sourcePrefixTruncation B.tree sign j (Fin.init u.val.2)
          (max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1)).terms ∧
      u.val.1 (Fin.last j.val) + u.val.2 (Fin.last j.val) = c := by
  classical
  let hd : j.val + 1 ≤ m := by omega
  have hu : u.val ∈ rawPrefixProductFiber A.tree B.tree sign hd (Fin.snoc α c) := by
    have huFin : u.val ∈
        (finite_rawPrefixProductFiber A.tree B.tree sign hd (Fin.snoc α c)).toFinset := by
      simpa [rawProductFiberFinset] using u.property
    exact (finite_rawPrefixProductFiber A.tree B.tree sign hd (Fin.snoc α c)).mem_toFinset.mp huFin
  have hrepr :
      (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val)),
        Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val))) = u.val := by
    exact Prod.ext (Fin.snoc_init_self _) (Fin.snoc_init_self _)
  rw [← hrepr] at hu
  have hsplit := (deriv_rawPrefixProductFiber_snoc_iff_local A.tree B.tree sign j α c hd
    (Fin.init u.val.1) (Fin.init u.val.2)
    (u.val.1 (Fin.last j.val)) (u.val.2 (Fin.last j.val))).mp hu
  rcases hsplit with ⟨hparent, hc₁, hc₂, hsum⟩
  have hparent' :
      (Fin.init u.val.1, Fin.init u.val.2) ∈ rawProductFiberFinset A B sign j.castSucc α := by
    simpa [rawProductFiberFinset] using
      (finite_rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt j.isLt) α).mem_toFinset.mpr
        hparent
  have hc' := ((sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).exact_terms c).mp hc
  have hcout : c < max 0 M + 1 := by
    change c < (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).cutoff
    simpa [sourcePrefixTruncation] using hc'.2
  have hmax : 0 ≤ max 0 M := le_max_left 0 M
  have hlower₂ : childLowerBound B.tree sign j (Fin.init u.val.2) ≤
      u.val.2 (Fin.last j.val) := childLowerBound_le B.tree sign j (Fin.init u.val.2) hc₂
  have hlower₁ : childLowerBound A.tree sign j (Fin.init u.val.1) ≤
      u.val.1 (Fin.last j.val) := childLowerBound_le A.tree sign j (Fin.init u.val.1) hc₁
  have hcut₁ : u.val.1 (Fin.last j.val) <
      max 0 (max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1) + 1 := by
    have hmin0 : min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) ≤ 0 := min_le_left _ _
    have hminB : min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) ≤
        childLowerBound B.tree sign j (Fin.init u.val.2) := min_le_right _ _
    have hpos : 0 < max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1 := by
      linarith
    rw [max_eq_right (le_of_lt hpos)]
    linarith
  have hcut₂ : u.val.2 (Fin.last j.val) <
      max 0 (max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1) + 1 := by
    have hmin0 : min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) ≤ 0 := min_le_left _ _
    have hminA : min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) ≤
        childLowerBound A.tree sign j (Fin.init u.val.1) := min_le_right _ _
    have hpos : 0 < max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1 := by
      linarith
    rw [max_eq_right (le_of_lt hpos)]
    linarith
  refine ⟨hparent', ?_, ?_, hsum⟩
  · exact ((sourcePrefixTruncation A.tree sign j (Fin.init u.val.1)
      (max 0 M - min 0 (childLowerBound B.tree sign j (Fin.init u.val.2)) + 1)).exact_terms _).mpr
        ⟨hc₁, hcut₁⟩
  · exact ((sourcePrefixTruncation B.tree sign j (Fin.init u.val.2)
      (max 0 M - min 0 (childLowerBound A.tree sign j (Fin.init u.val.1)) + 1)).exact_terms _).mpr
        ⟨hc₂, hcut₂⟩

private theorem deriv_rawProduct_source_children_regroup
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ)
    (value : Space (j.val + 1) × Space (j.val + 1) → ℂ) :
    (∑ c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms,
      ∑ u : RawProductIndex A B sign j.succ (Fin.snoc α c), value u.val) =
      ∑ u : RawProductIndex A B sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation A.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound B.tree sign j u.val.2) + 1)).terms,
          ∑ c ∈ (sourcePrefixTruncation B.tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound A.tree sign j u.val.1) + 1)).terms,
            if a + c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree)
                sign j α M).terms
            then value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 c) else 0 := by
  classical
  let output := (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms
  let Parent := RawProductIndex A B sign j.castSucc α
  let Achild : Parent → Type := fun q =>
    {a : ℝ // a ∈ (sourcePrefixTruncation A.tree sign j q.val.1
      (max 0 M - min 0 (childLowerBound B.tree sign j q.val.2) + 1)).terms}
  let Base : Type := Σ q : Parent, Achild q
  let Bchild : Base → Type := fun x =>
    {c : ℝ // c ∈ ((sourcePrefixTruncation B.tree sign j x.1.val.2
      (max 0 M - min 0 (childLowerBound A.tree sign j x.1.val.1) + 1)).terms).filter
        (fun c => x.2.val + c ∈ output)}
  let Left : Type := Σ c : {c : ℝ // c ∈ output},
    RawProductIndex A B sign j.succ (Fin.snoc α c.val)
  let Right : Type := Σ x : Base, Bchild x
  letI : Fintype Parent := inferInstance
  letI : ∀ q : Parent, Fintype (Achild q) := fun q =>
    Finset.fintypeCoeSort (sourcePrefixTruncation A.tree sign j q.val.1
      (max 0 M - min 0 (childLowerBound B.tree sign j q.val.2) + 1)).terms
  letI : Fintype Base := inferInstance
  letI : ∀ x : Base, Fintype (Bchild x) := fun x =>
    Finset.fintypeCoeSort (((sourcePrefixTruncation B.tree sign j x.1.val.2
      (max 0 M - min 0 (childLowerBound A.tree sign j x.1.val.1) + 1)).terms).filter
        (fun c => x.2.val + c ∈ output))
  letI : Fintype Left := inferInstance
  letI : Fintype Right := inferInstance
  let leftWeight : Left → ℂ := fun x => value x.2.val
  let rightWeight : Right → ℂ := fun y =>
    value (Fin.snoc y.1.1.val.1 y.1.2.val, Fin.snoc y.1.1.val.2 y.2.val)
  let forward (x : Left) : Right := by
    let c := x.1.val
    let u := x.2
    let hc := deriv_rawProduct_source_children_coverage_local A B sign j α M c x.1.property u
    let q : Parent := ⟨(Fin.init u.val.1, Fin.init u.val.2), hc.1⟩
    let a : Achild q := ⟨u.val.1 (Fin.last j.val), hc.2.1⟩
    let base : Base := ⟨q, a⟩
    let d : Bchild base := ⟨u.val.2 (Fin.last j.val), by
      apply Finset.mem_filter.mpr
      refine ⟨hc.2.2.1, ?_⟩
      change u.val.1 (Fin.last j.val) + u.val.2 (Fin.last j.val) ∈ output
      rw [hc.2.2.2]
      exact x.1.property⟩
    exact ⟨base, d⟩
  let backward (y : Right) : Left := by
    let q := y.1.1
    let a := y.1.2
    let d := y.2
    have hd := Finset.mem_filter.mp d.property
    let c := a.val + d.val
    have hq : q.val ∈ rawPrefixProductFiber A.tree B.tree sign
        (Nat.le_of_lt j.isLt) α := by
      simpa [rawProductFiberFinset] using q.property
    have haChildren := ((sourcePrefixTruncation A.tree sign j q.val.1
      (max 0 M - min 0 (childLowerBound B.tree sign j q.val.2) + 1)).exact_terms a.val).mp a.property
    have hdChildren := ((sourcePrefixTruncation B.tree sign j q.val.2
      (max 0 M - min 0 (childLowerBound A.tree sign j q.val.1) + 1)).exact_terms d.val).mp hd.1
    have hu : (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 d.val) ∈
        rawPrefixProductFiber A.tree B.tree sign (by omega : j.val + 1 ≤ m)
          (Fin.snoc α c) := by
      apply (deriv_rawPrefixProductFiber_snoc_iff_local A.tree B.tree sign j α c
        (by omega : j.val + 1 ≤ m) q.val.1 q.val.2 a.val d.val).mpr
      exact ⟨hq, haChildren.1, hdChildren.1, rfl⟩
    have hufin : (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 d.val) ∈
        rawProductFiberFinset A B sign j.succ (Fin.snoc α c) := by
      simpa [rawProductFiberFinset] using
        (finite_rawPrefixProductFiber A.tree B.tree sign
          (by omega : j.val + 1 ≤ m) (Fin.snoc α c)).mem_toFinset.mpr hu
    let u : RawProductIndex A B sign j.succ (Fin.snoc α c) :=
      ⟨(Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 d.val), hufin⟩
    let c' : {c : ℝ // c ∈ output} := ⟨c, hd.2⟩
    exact ⟨c', u⟩
  have hleft : ∀ x : Left, backward (forward x) = x := by
    intro x
    rcases x with ⟨c, u⟩
    have hcov := deriv_rawProduct_source_children_coverage_local A B sign j α M
      c.val c.property u
    ext <;> simp [forward, backward, Left, Right, Base, Parent, Achild, Bchild,
      hcov.2.2.2, Fin.snoc_init_self]
  have hright : ∀ y : Right, forward (backward y) = y := by
    intro y
    rcases y with ⟨x, d⟩
    rcases x with ⟨q, a⟩
    ext <;> simp [forward, backward, Left, Right, Base, Parent, Achild, Bchild,
      Fin.snoc_init_self, Fin.init_snoc]
  have hbij : Function.Bijective forward := by
    constructor
    · intro x₁ x₂ heq
      calc
        x₁ = backward (forward x₁) := (hleft x₁).symm
        _ = backward (forward x₂) := congrArg backward heq
        _ = x₂ := hleft x₂
    · intro y
      exact ⟨backward y, hright y⟩
  have hweights : ∀ x : Left, leftWeight x = rightWeight (forward x) := by
    intro x
    rcases x with ⟨c, u⟩
    simp [forward, leftWeight, rightWeight, Left, Right, Base, Parent, Achild, Bchild,
      Fin.snoc_init_self]
  have hleftSum :
      (∑ c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms,
        ∑ u : RawProductIndex A B sign j.succ (Fin.snoc α c), value u.val) =
        ∑ x : Left, leftWeight x := by
    rw [← Finset.sum_attach output]
    rw [Finset.sum_sigma']
    simp [Left, output, leftWeight, ← Finset.univ_eq_attach]
  have hrightSum :
      (∑ q : RawProductIndex A B sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation A.tree sign j q.val.1
            (max 0 M - min 0 (childLowerBound B.tree sign j q.val.2) + 1)).terms,
          ∑ c ∈ (sourcePrefixTruncation B.tree sign j q.val.2
              (max 0 M - min 0 (childLowerBound A.tree sign j q.val.1) + 1)).terms,
            if a + c ∈ output
            then value (Fin.snoc q.val.1 a, Fin.snoc q.val.2 c) else 0) =
        ∑ y : Right, rightWeight y := by
    simp_rw [← Finset.sum_filter]
    calc
      _ = ∑ q : Parent,
          ∑ a : Achild q,
            ∑ c : Bchild ⟨q, a⟩,
              value (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 c.val) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_attach]
        simp only [Achild, Finset.attach_eq_univ]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_attach]
        rfl
      _ = ∑ y : Right, rightWeight y := by
        rw [Finset.sum_sigma']
        rw [Finset.sum_sigma']
        simp [Right, Base, rightWeight, Finset.univ_sigma_univ]
  calc
    (∑ c ∈ (sourcePrefixTruncation (rawProductTree A.tree B.tree) sign j α M).terms,
        ∑ u : RawProductIndex A B sign j.succ (Fin.snoc α c), value u.val) =
        ∑ x : Left, leftWeight x := hleftSum
    _ = ∑ y : Right, rightWeight y := Fintype.sum_bijective forward hbij leftWeight rightWeight hweights
    _ = (∑ q : RawProductIndex A B sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation A.tree sign j q.val.1
            (max 0 M - min 0 (childLowerBound B.tree sign j q.val.2) + 1)).terms,
          ∑ c ∈ (sourcePrefixTruncation B.tree sign j q.val.2
              (max 0 M - min 0 (childLowerBound A.tree sign j q.val.1) + 1)).terms,
            if a + c ∈ output
            then value (Fin.snoc q.val.1 a, Fin.snoc q.val.2 c) else 0) := hrightSum.symm

private theorem deriv_mixed_source_child_factor_coverage
    {t : TransitionRequest m} {a : ℝ} {q : Fin m}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms)
    (hproduct : a ∈ (rawProductTree
      (weightFamily T.atlas p π q).tree
      (prefixFamily (symAtlas T.atlas σ q) q 0).tree).children
        t.sign t.band t.prefixValues)
    (u : RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign t.band.succ
      (Fin.snoc t.prefixValues a)) :
    (Fin.init u.val.1, Fin.init u.val.2) ∈
        rawProductFiberFinset (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign t.band.castSucc t.prefixValues ∧
      u.val.1 (Fin.last t.band.val) ∈
        (sourcePrefixTruncation (weightFamily T.atlas p π q).tree t.sign t.band
          (Fin.init u.val.1)
          (max 0 t.budget - min 0 (childLowerBound
            (prefixFamily (symAtlas T.atlas σ q) q 0).tree t.sign t.band
            (Fin.init u.val.2)) + 1)).terms ∧
      u.val.2 (Fin.last t.band.val) ∈
        (sourcePrefixTruncation (prefixFamily (symAtlas T.atlas σ q) q 0).tree
          t.sign t.band (Fin.init u.val.2)
          (max 0 t.budget - min 0 (childLowerBound
            (weightFamily T.atlas p π q).tree t.sign t.band
            (Fin.init u.val.1)) + 1)).terms ∧
      u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = a := by
  have ha' := ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
    t.prefixValues t.budget).exact_terms a).mp ha
  have hproductTrunc : a ∈ (sourcePrefixTruncation
      (rawProductTree (weightFamily T.atlas p π q).tree
        (prefixFamily (symAtlas T.atlas σ q) q 0).tree)
      t.sign t.band t.prefixValues t.budget).terms :=
    ((sourcePrefixTruncation (rawProductTree (weightFamily T.atlas p π q).tree
      (prefixFamily (symAtlas T.atlas σ q) q 0).tree)
      t.sign t.band t.prefixValues t.budget).exact_terms a).mpr ⟨hproduct, ha'.2⟩
  exact deriv_rawProduct_source_children_coverage_local
    (weightFamily T.atlas p π q) (prefixFamily (symAtlas T.atlas σ q) q 0)
    t.sign t.band t.prefixValues t.budget a hproductTrunc u

private def deriv_weightFamily_representativeAt
    (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (V.raw sign α) lift x) :
    RepresentativeAt ((weightFamily V p π q).raw sign α) lift x := by
  classical
  by_cases h : q.val < α.1.val ∧ UnderPrefix p π α
  · let c := ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)
    let f := liftedConstant Tag (n + k) c
    let rep : AddRep f (V.raw sign α) := {
      lift := lift
      repF := lift
      repG := r.representative
      coherentF := rfl
      coherentG := r.same_lift }
    have heq : (weightFamily V p π q).raw sign α = liftedMul f (V.raw sign α) := by
      simp [weightFamily, h, c, f]
    exact heq ▸ ⟨rep, ⟨Set.mem_univ _, r.contains⟩, rfl⟩
  · have heq : (weightFamily V p π q).raw sign α =
        liftedConstant Tag (n + k) 0 := by
      simp [weightFamily, h]
    exact heq ▸ ⟨lift, Set.mem_univ _, rfl⟩

private def deriv_prefixFamily_representativeAt
    (V : PacketAtlas Tag F n b) (q : Fin m) (sign : Bool) (α : PacketLabel m)
    (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (V.raw sign α) lift x) :
    RepresentativeAt ((prefixFamily V q 0).raw sign α) lift x := by
  classical
  by_cases h : UnderPrefix q 0 α
  · have heq : (prefixFamily V q 0).raw sign α = V.raw sign α := by
      simp [prefixFamily, h]
    exact heq ▸ r
  · have heq : (prefixFamily V q 0).raw sign α =
        liftedConstant Tag (n + k) 0 := by
      simp [prefixFamily, h]
    exact heq ▸ ⟨lift, Set.mem_univ _, rfl⟩

private def deriv_add_representativeAt {d : ℕ} {F G : LiftedFunction Tag d}
    (lift : Tag) (x : ComplexSpace d)
    (rF : RepresentativeAt F lift x) (rG : RepresentativeAt G lift x) :
    RepresentativeAt (liftedAdd F G) lift x := by
  let r : AddRep F G := {
    lift := lift
    repF := rF.representative
    repG := rG.representative
    coherentF := rF.same_lift
    coherentG := rG.same_lift }
  exact ⟨r, ⟨rF.contains, rG.contains⟩, rfl⟩

private noncomputable def deriv_evaluation_representativeAt
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E₀ : PacketEvaluation C T₀} {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E₀)
    (sign : Bool) (α : PacketLabel m) (z : ℂ) (hz : z ∈ L.domain sign α) :
    RepresentativeAt (V.raw sign α) (L.raw sign α).lift (T₀.input z) := by
  classical
  let hrep := (L.raw sign α).locally_represented z hz
  let U := Classical.choose hrep
  let hrep' := Classical.choose_spec hrep
  let r := Classical.choose hrep'
  have hspec := Classical.choose_spec hrep'
  exact ⟨r, (hspec.2.2.2 z ⟨hspec.2.1, hz⟩).1, hspec.2.2.1⟩

private noncomputable def deriv_weightFamily_representativeAt_of
    (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (r : ∀ h : q.val < α.1.val ∧ UnderPrefix p π α,
      RepresentativeAt (V.raw sign α) lift x) :
    RepresentativeAt ((weightFamily V p π q).raw sign α) lift x := by
  classical
  by_cases h : q.val < α.1.val ∧ UnderPrefix p π α
  · exact deriv_weightFamily_representativeAt V p π q sign α lift x (r h)
  · have heq : (weightFamily V p π q).raw sign α = liftedConstant Tag (n + k) 0 := by
      simp [weightFamily, h]
    exact heq ▸ ⟨lift, Set.mem_univ _, rfl⟩

private noncomputable def deriv_prefixFamily_representativeAt_of
    (V : PacketAtlas Tag F n b) (q : Fin m) (sign : Bool) (α : PacketLabel m)
    (lift : Tag) (x : ComplexSpace (n + k))
    (r : ∀ h : UnderPrefix q 0 α, RepresentativeAt (V.raw sign α) lift x) :
    RepresentativeAt ((prefixFamily V q 0).raw sign α) lift x := by
  classical
  by_cases h : UnderPrefix q 0 α
  · exact deriv_prefixFamily_representativeAt V q sign α lift x (r h)
  · have heq : (prefixFamily V q 0).raw sign α = liftedConstant Tag (n + k) 0 := by
      simp [prefixFamily, h]
    exact heq ▸ ⟨lift, Set.mem_univ _, rfl⟩

private noncomputable def deriv_mixedProduct_representativeAt
    (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (lift : Tag) (x : ComplexSpace (n + k))
    (left : ∀ u : RawProductIndex (weightFamily V p π q)
        (prefixFamily (S q) q 0) sign d μ,
      ∀ h : q.val < d.val ∧ UnderPrefix p π ⟨d, u.val.1⟩,
        RepresentativeAt (V.raw sign ⟨d, u.val.1⟩) lift x)
    (right : ∀ u : RawProductIndex (weightFamily V p π q)
        (prefixFamily (S q) q 0) sign d μ,
      ∀ h : UnderPrefix q 0 ⟨d, u.val.2⟩,
        RepresentativeAt ((S q).raw sign ⟨d, u.val.2⟩) lift x) :
    RepresentativeAt (liftedRawProduct (weightFamily V p π q)
      (prefixFamily (S q) q 0) sign d μ) lift x := by
  classical
  exact rawProductRepresentativeAt (weightFamily V p π q) (prefixFamily (S q) q 0)
    sign d μ lift x
    (fun u => deriv_weightFamily_representativeAt_of V p π q sign ⟨d, u.val.1⟩
      lift x (left u))
    (fun u => deriv_prefixFamily_representativeAt_of (S q) q sign ⟨d, u.val.2⟩
      lift x (right u))

private noncomputable def deriv_childLift
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    (E₀ : PacketEvaluation C T₀) (sign : Bool) (band : Fin m) : Tag :=
  if h : band.val + 1 < m then E₀.lift sign ⟨band.val + 1, h⟩ else E₀.terminalLift sign

private theorem deriv_tailEvalOn_child_lift
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E₀ : PacketEvaluation C T₀} {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E₀)
    (sign : Bool) (band : Fin m) (pref : Space band.val) (a : ℝ) :
    (L.raw sign (PacketLabel.child band pref a)).lift = deriv_childLift E₀ sign band := by
  by_cases hnext : band.val + 1 < m
  · let next : Fin m := ⟨band.val + 1, hnext⟩
    have hlabel : PacketLabel.child band pref a =
        ⟨next.castSucc, Fin.snoc pref a⟩ := by
      apply Sigma.ext
      · apply Fin.ext
        rfl
      · rfl
    rw [hlabel, L.lift]
    simp [deriv_childLift, hnext, next]
  · have hlast : band.val + 1 = m := by omega
    let ν := castLeaf (PacketLabel.child band pref a) hlast
    have hleaf : PacketLabel.child band pref a = PacketLabel.leaf m ν :=
      Hilbert16.PacketCalculus.packetLabel_eq_leaf' _ hlast
    rw [hleaf, L.terminal_lift]
    simp [deriv_childLift, hnext, ν]

private noncomputable def deriv_evaluation_parent_representativeAt
    {S : PacketRequest m n k b} {W : PacketRequest m n k b}
    {T₀ : PacketTest F n b W} {E₀ : PacketEvaluation C T₀}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E₀)
    (sign : Bool) (band : Fin m) (pref : Space band.val) (z : ℂ)
    (hz : z ∈ L.domain sign ⟨band.castSucc, pref⟩) :
    RepresentativeAt (V.raw sign ⟨band.castSucc, pref⟩)
      (E₀.lift sign band) (T₀.input z) := by
  let r := deriv_evaluation_representativeAt L sign ⟨band.castSucc, pref⟩ z hz
  exact ⟨r.representative, r.contains,
    r.same_lift.trans (L.lift sign band pref)⟩

private noncomputable def deriv_evaluation_child_representativeAt
    {S : PacketRequest m n k b} {W : PacketRequest m n k b}
    {T₀ : PacketTest F n b W} {E₀ : PacketEvaluation C T₀}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E₀)
    (sign : Bool) (band : Fin m) (pref : Space band.val) (a : ℝ) (z : ℂ)
    (hz : z ∈ L.domain sign (PacketLabel.child band pref a)) :
    RepresentativeAt (V.raw sign (PacketLabel.child band pref a))
      (deriv_childLift E₀ sign band) (T₀.input z) := by
  let r := deriv_evaluation_representativeAt L sign (PacketLabel.child band pref a) z hz
  exact ⟨r.representative, r.contains,
    r.same_lift.trans (deriv_tailEvalOn_child_lift L sign band pref a)⟩

private theorem deriv_bandFold_representativeAt {Tag : Type} {d : ℕ}
    (p : Fin m) (L : List (Fin m)) (factor : Fin m → LiftedFunction Tag d)
    (lift : Tag) (x : ComplexSpace d)
    (rFactor : ∀ q, q ∈ bandsFrom p → RepresentativeAt (factor q) lift x)
    (hL : ∀ q, q ∈ L → q ∈ bandsFrom p) :
    Nonempty (RepresentativeAt
      (L.foldr (fun q acc => liftedAdd (factor q) acc) (liftedConstant Tag d 0)) lift x) := by
  induction L with
  | nil => exact ⟨⟨lift, Set.mem_univ _, rfl⟩⟩
  | cons q L ih =>
      have hq : q ∈ bandsFrom p := hL q List.mem_cons_self
      have htail : ∀ r, r ∈ L → r ∈ bandsFrom p := by
        intro r hr
        exact hL r (List.mem_cons_of_mem q hr)
      obtain ⟨rTail⟩ := ih htail
      exact ⟨deriv_add_representativeAt lift x (rFactor q hq) rTail⟩

private noncomputable def deriv_slotTerm_representativeAt
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (tail : RepresentativeAt (V.raw sign α) lift x) :
    RepresentativeAt (derivSlotTerm V slot sign α) lift x := by
  classical
  unfold derivSlotTerm
  by_cases hreach : Hilbert16.PacketCalculus.reachableRawPrefix V.tree sign
      (Nat.lt_succ_iff.mp α.1.isLt) α.2
  · rw [if_pos hreach]
    exact jetRepresentativeAt tail [slot]
  · rw [if_neg hreach]
    exact ⟨lift, Set.mem_univ _, rfl⟩

private theorem derivRaw_representativeAt
    (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (tail : RepresentativeAt (V.raw sign α) lift x)
    (products : ∀ q, q ∈ bandsFrom p →
      RepresentativeAt
        (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0)
          sign α.1 α.2) lift x) :
    Nonempty (RepresentativeAt (derivRaw V S p π slot sign α) lift x) := by
  classical
  let slotRep := deriv_slotTerm_representativeAt V slot sign α lift x tail
  by_cases hle : α.1.val ≤ p.val
  · have heq : derivRaw V S p π slot sign α = derivSlotTerm V slot sign α := by
      unfold derivRaw
      rw [if_pos hle]
    exact ⟨by rw [heq]; exact slotRep⟩
  · have hmixed : Nonempty (RepresentativeAt (mixedRaw V S p π sign α) lift x) := by
      dsimp only [mixedRaw]
      exact deriv_bandFold_representativeAt p
        ((bandsFrom p).toList.filter fun q => q.val < α.1.val)
        (fun q => liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0)
          sign α.1 α.2) lift x
        (fun q hq => products q hq)
        (by
          intro q hq
          exact Finset.mem_toList.mp (List.mem_filter.mp hq).1)
    obtain ⟨mixed⟩ := hmixed
    have heq : derivRaw V S p π slot sign α =
        liftedAdd (derivSlotTerm V slot sign α) (mixedRaw V S p π sign α) := by
      unfold derivRaw
      rw [if_neg hle]
    exact ⟨by rw [heq]; exact deriv_add_representativeAt lift x slotRep mixed⟩

private theorem deriv_bandFold_representativeAt_filtered {Tag : Type} {d : ℕ}
    (L : List (Fin m)) (factor : Fin m → LiftedFunction Tag d)
    (lift : Tag) (x : ComplexSpace d)
    (rFactor : ∀ q, q ∈ L → RepresentativeAt (factor q) lift x) :
    Nonempty (RepresentativeAt
      (L.foldr (fun q acc => liftedAdd (factor q) acc) (liftedConstant Tag d 0)) lift x) := by
  induction L with
  | nil => exact ⟨⟨lift, Set.mem_univ _, rfl⟩⟩
  | cons q L ih =>
      obtain ⟨rTail⟩ := ih (fun r hr => rFactor r (List.mem_cons_of_mem q hr))
      exact ⟨deriv_add_representativeAt lift x (rFactor q List.mem_cons_self) rTail⟩

/-- The derivative raw at a label, from a representative of its slot term and representatives of
the mixed products at the filtered bands: the slot term alone at the labels of the owning band
and below, and the slot term plus the mixed part above it. -/
private theorem deriv_slot_mixed_representativeAt
    (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (slotRep : RepresentativeAt (derivSlotTerm V slot sign α) lift x)
    (products : ∀ q, q ∈ (bandsFrom p).toList.filter (fun q => q.val < α.1.val) →
      RepresentativeAt
        (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0)
          sign α.1 α.2) lift x) :
    Nonempty (RepresentativeAt (derivRaw V S p π slot sign α) lift x) := by
  classical
  by_cases hle : α.1.val ≤ p.val
  · have heq : derivRaw V S p π slot sign α = derivSlotTerm V slot sign α := by
      simp [derivRaw, hle]
    rw [heq]
    exact ⟨slotRep⟩
  · have hmixed : Nonempty (RepresentativeAt (mixedRaw V S p π sign α) lift x) := by
      dsimp only [mixedRaw]
      exact deriv_bandFold_representativeAt_filtered
        ((bandsFrom p).toList.filter fun q => q.val < α.1.val)
        (fun q => liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0)
          sign α.1 α.2) lift x
        (fun q hq => products q hq)
    obtain ⟨mixed⟩ := hmixed
    have heq : derivRaw V S p π slot sign α =
        liftedAdd (derivSlotTerm V slot sign α) (mixedRaw V S p π sign α) := by
      simp [derivRaw, hle]
    rw [heq]
    exact ⟨deriv_add_representativeAt lift x slotRep mixed⟩

private theorem derivRaw_representativeAt_filtered
    (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (tail : RepresentativeAt (V.raw sign α) lift x)
    (products : ∀ q, q ∈ (bandsFrom p).toList.filter (fun q => q.val < α.1.val) →
      RepresentativeAt
        (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0)
          sign α.1 α.2) lift x) :
    Nonempty (RepresentativeAt (derivRaw V S p π slot sign α) lift x) := by
  -- Reachability cases: `derivRaw` now uses `derivSlotTerm` (OwningSymbols/DerivDefs.lean): the slot jet of the
  -- input raw at a prefix reachable on the input tail tree, zero elsewhere; unfold `derivSlotTerm` and split on reachability.
  exact deriv_slot_mixed_representativeAt V S p π slot sign α lift x
    (by
      unfold derivSlotTerm
      split
      · exact jetRepresentativeAt tail [slot]
      · exact ⟨lift, Set.mem_univ _, rfl⟩)
    products

/-- An output label of the derivative request is a label of the tail request. -/
private theorem output_label_tail (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m}
    (hα : (sign, x) ∈ (tailRequested p π R).labels) :
    (sign, x) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  classical
  simp only [tailRequested, Finset.mem_union] at hα ⊢
  rcases hα with hα | hα
  · refine Or.inl ?_
    simp only [derivTailRequest, Finset.mem_union]
    exact Or.inl (Or.inl hα)
  · exact Or.inr hα

/-- A label strictly above the owning band already belongs to the original request. -/
private theorem high_label_mem (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m}
    (hα : (sign, x) ∈ (tailRequested p π R).labels)
    (hhigh : p.val < x.1.val) : (sign, x) ∈ R.labels := by
  classical
  simp only [tailRequested, Finset.mem_union] at hα
  rcases hα with hα | hroot
  · exact hα
  · exfalso
    have hval : x.1.val = p.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hroot
      rcases hroot with h | h
      · have h1 : x.1 = (⟨p.castSucc, π⟩ : PacketLabel m).1 :=
          congrArg (fun t : Bool × PacketLabel m => t.2.1) h
        exact congrArg (Fin.val : Fin (m + 1) → ℕ) h1
      · have h1 : x.1 = (⟨p.castSucc, π⟩ : PacketLabel m).1 :=
          congrArg (fun t : Bool × PacketLabel m => t.2.1) h
        exact congrArg (Fin.val : Fin (m + 1) → ℕ) h1
    exact lt_irrefl _ (hval ▸ hhigh)

private theorem slot_derivative_mem (R : PacketRequest m n k b)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives) :
    word ++ [slot] ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives := by
  classical
  simp only [derivTailRequest, slotWords, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨word, hw, rfl⟩

private theorem sub_derivative_tail (R : PacketRequest m n k b)
    {word v : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    (hv : List.Sublist v word) :
    v ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives := by
  classical
  simp only [derivTailRequest, slotWords, Finset.mem_union]
  exact Or.inl (R.derivatives_sublist word hw v hv)

private theorem sub_derivative_symbol (R : PacketRequest m n k b) {q : Fin m}
    {word v : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    (hv : List.Sublist v word) :
    v ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).derivatives :=
  R.derivatives_sublist word hw v hv

/-- Derivative sets are unchanged by adding the requested root labels. -/
private theorem tail_derivatives_eq (R : PacketRequest m n k b) :
    (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives =
      (tailRequested p π
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).derivatives := by
  unfold tailRequested
  rfl

private theorem symbol_derivatives_eq (q : Fin m) (R : PacketRequest m n k b) :
    (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).derivatives =
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).derivatives := by
  unfold requestedTailRequest
  rfl

/-- A contributing left fiber label is requested of the tail. -/
private theorem fiber_tail_mem (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m}
    {q : Fin m} (hα : (sign, x) ∈ R.labels) (hq : p ≤ q)
    (hql : q.val < x.1.val) (pr : Space x.1.val × Space x.1.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2)
    (hU1 : UnderPrefix p π ⟨x.1, pr.1⟩) (_hU2 : UnderPrefix q 0 ⟨x.1, pr.2⟩) :
    (sign, ⟨x.1, pr.1⟩) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  classical
  have hlist : (sign, (⟨x.1, pr.1⟩ : PacketLabel m)) ∈
      derivTailFiberLabels T.atlas (symAtlas T.atlas σ) p π (sign, x) := by
    unfold derivTailFiberLabels
    refine List.mem_flatMap.mpr ⟨q, ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr ?_, decide_eq_true ?_⟩
      · simp only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hq
      · exact hql
    · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
      refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true ?_⟩
      exact hU1
  have hfin : (sign, (⟨x.1, pr.1⟩ : PacketLabel m)) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).labels := by
    simp only [derivTailRequest, Finset.mem_union]
    exact Or.inl (Or.inr (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨(sign, x), Finset.mem_toList.mpr hα, hlist⟩)))
  exact Finset.mem_union_left _ hfin

/-- A contributing right fiber label is requested of the symbol at band `q`. -/
private theorem fiber_symbol_mem (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m}
    {q : Fin m} (hα : (sign, x) ∈ R.labels) (_hq : p ≤ q)
    (hql : q.val < x.1.val) (pr : Space x.1.val × Space x.1.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2)
    (_hU1 : UnderPrefix p π ⟨x.1, pr.1⟩) (hU2 : UnderPrefix q 0 ⟨x.1, pr.2⟩) :
    (sign, ⟨x.1, pr.2⟩) ∈
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
  classical
  have hlist : (sign, (⟨x.1, pr.2⟩ : PacketLabel m)) ∈
      derivSymbolFiberLabels T.atlas (symAtlas T.atlas σ) p π q (sign, x) := by
    unfold derivSymbolFiberLabels
    split_ifs with hlt
    · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
      refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true ?_⟩
      exact hU2
    · exact absurd hql hlt
  have hfin : (sign, (⟨x.1, pr.2⟩ : PacketLabel m)) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).labels := by
    simp only [derivSymbolRequest, Finset.mem_union]
    refine Or.inl ?_
    refine List.mem_toFinset.mpr ?_
    refine List.mem_flatMap.mpr ⟨(sign, x), Finset.mem_toList.mpr hα, hlist⟩
  exact Finset.mem_union_left _ hfin

private theorem deriv_transitionWeightJet_eq_rateRepresentative
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (sign : Bool) (j : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T.input z ∈ (C.logarithm sign j j).domain rate)
    (htag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    transitionWeightJet E sign j c word z =
      complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y))) (T.input z) := by
  obtain ⟨U, room, hU, hzU, hroomLift, hcoverage⟩ :=
    bandMonomial_local_coverage E sign j 0 z hz
  have hroom : T.input z ∈ room.domain := hcoverage z ⟨hzU, hz⟩
  let U' := room.domain ∩ (C.logarithm sign j j).domain rate
  have hU' : IsOpen U' := room.domain_open.inter ((C.logarithm sign j j).domain_open rate)
  have hzU' : T.input z ∈ U' := ⟨hroom, hrate⟩
  have hlogEq : ∀ y ∈ U',
      (C.logarithm sign j j).value (room.logarithm j) y =
        (C.logarithm sign j j).value rate y := by
    intro y hy
    exact (C.logarithm sign j j).overlap (room.logarithm j) rate
      ((room.logarithm_lift j).trans (hroomLift.trans htag.symm))
      ⟨((room.mem_domain y).mp hy.1).1 j, hy.2⟩
  have hnear : (fun y => Complex.exp (-(c : ℂ) * room.scaleValue j y)) =ᶠ[𝓝 (T.input z)]
      (fun y => Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value rate y))) := by
    apply Filter.eventually_of_mem (hU'.mem_nhds hzU')
    intro y hy
    change Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value (room.logarithm j) y)) =
      Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value rate y))
    exact congrArg (fun x => Complex.exp (-(c : ℂ) * Complex.exp x)) (hlogEq y hy)
  have hjetEq := (complexIndependentJet_eventuallyEq hnear word).self_of_nhds
  have hweight := transitionWeightJet_eq_complexIndependentJet
    E sign j c word hz room hroom hroomLift
  calc
    transitionWeightJet E sign j c word z =
        complexIndependentJet word (fun y => Complex.exp (-(c : ℂ) * room.scaleValue j y))
          (T.input z) := hweight.symm
    _ = complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y))) (T.input z) := hjetEq

private theorem deriv_factor_budget_covers_parent_rate (M L : ℝ) :
    M + max 0 (1 / 4 - L) ≤ max 0 M - min 0 L + 1 := by
  have hrate : max 0 (1 / 4 - L) ≤ -min 0 L + 1 := by
    by_cases hL : 0 ≤ L
    · have h0 : 0 ≤ -min 0 L + 1 := by rw [min_eq_left hL]; norm_num
      have h1 : 1 / 4 - L ≤ -min 0 L + 1 := by
        rw [min_eq_left hL]
        nlinarith
      exact max_le_iff.mpr ⟨h0, h1⟩
    · have hL' : L < 0 := lt_of_not_ge hL
      rw [min_eq_right hL'.le, max_eq_right (by linarith)]
      nlinarith
  have hM : M ≤ max 0 M := le_max_right _ _
  have htotal : M + max 0 (1 / 4 - L) ≤ max 0 M + (-min 0 L + 1) :=
    by linarith
  calc
    _ ≤ max 0 M + (-min 0 L + 1) := htotal
    _ = _ := by ring

private def derivTransition_wordConvolution {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) : ℂ :=
  ((wordSplits word).map fun uv => f uv.1 * g uv.2).sum

private theorem derivTransition_wordConvolution_cons {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (slot : ComplexDerivativeSlot d) (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution f g (slot :: word) =
      derivTransition_wordConvolution (fun u => f (slot :: u)) g word +
        derivTransition_wordConvolution f (fun v => g (slot :: v)) word := by
  simp [derivTransition_wordConvolution, wordSplits, List.map_append,
    List.sum_append, List.map_map, Function.comp_def]

private theorem derivTransition_wordConvolution_add_left {d : ℕ}
    (f g h : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution (fun u => f u + g u) h word =
      derivTransition_wordConvolution f h word + derivTransition_wordConvolution g h word := by
  unfold derivTransition_wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      dsimp at ih
      simp only [add_mul] at ih
      rw [ih]
      ring

private theorem derivTransition_wordConvolution_add_right {d : ℕ}
    (f g h : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution f (fun u => g u + h u) word =
      derivTransition_wordConvolution f g word + derivTransition_wordConvolution f h word := by
  unfold derivTransition_wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      dsimp at ih
      simp only [mul_add] at ih
      rw [ih]
      ring

private theorem derivTransition_wordSplits_weight_pair_exchange {d : ℕ}
    (word : List (ComplexDerivativeSlot d))
    (A B F G : List (ComplexDerivativeSlot d) → ℂ) :
    ((wordSplits word).map fun uv =>
      ((wordSplits uv.1).map fun ab => A ab.1 * F ab.2).sum *
        ((wordSplits uv.2).map fun cd => B cd.1 * G cd.2).sum).sum =
      ((wordSplits word).map fun uv =>
        ((wordSplits uv.1).map fun ab => A ab.1 * B ab.2).sum *
          ((wordSplits uv.2).map fun cd => F cd.1 * G cd.2).sum).sum := by
  change derivTransition_wordConvolution
      (derivTransition_wordConvolution A F)
      (derivTransition_wordConvolution B G) word =
    derivTransition_wordConvolution
      (derivTransition_wordConvolution A B)
      (derivTransition_wordConvolution F G) word
  induction word generalizing A B F G with
  | nil => simp [derivTransition_wordConvolution, wordSplits] <;> ring
  | cons slot word ih =>
      rw [derivTransition_wordConvolution_cons, derivTransition_wordConvolution_cons]
      have hAF : (fun u => derivTransition_wordConvolution A F (slot :: u)) =
          (fun u => derivTransition_wordConvolution (fun a => A (slot :: a)) F u +
            derivTransition_wordConvolution A (fun f => F (slot :: f)) u) := by
        funext u
        exact derivTransition_wordConvolution_cons A F slot u
      have hBG : (fun u => derivTransition_wordConvolution B G (slot :: u)) =
          (fun u => derivTransition_wordConvolution (fun b => B (slot :: b)) G u +
            derivTransition_wordConvolution B (fun g => G (slot :: g)) u) := by
        funext u
        exact derivTransition_wordConvolution_cons B G slot u
      have hAB : (fun u => derivTransition_wordConvolution A B (slot :: u)) =
          (fun u => derivTransition_wordConvolution (fun a => A (slot :: a)) B u +
            derivTransition_wordConvolution A (fun b => B (slot :: b)) u) := by
        funext u
        exact derivTransition_wordConvolution_cons A B slot u
      have hFG : (fun u => derivTransition_wordConvolution F G (slot :: u)) =
          (fun u => derivTransition_wordConvolution (fun f => F (slot :: f)) G u +
            derivTransition_wordConvolution F (fun g => G (slot :: g)) u) := by
        funext u
        exact derivTransition_wordConvolution_cons F G slot u
      rw [hAF, derivTransition_wordConvolution_add_left,
        hBG, derivTransition_wordConvolution_add_right,
        hAB, derivTransition_wordConvolution_add_left,
        hFG, derivTransition_wordConvolution_add_right]
      rw [ih (fun a => A (slot :: a)) B F G,
        ih A B (fun f => F (slot :: f)) G,
        ih A (fun b => B (slot :: b)) F G,
        ih A B F (fun g => G (slot :: g))]
      ring

private theorem derivTransition_list_sum_sub {α : Type*}
    (l : List α) (f g : α → ℂ) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        _ = (f x - g x) + ((List.map f l).sum - (List.map g l).sum) := by ring
        _ = _ := by rw [ih]

private theorem deriv_transition_split_remainder_bound
    {d : ℕ} (word : List (ComplexDerivativeSlot d)) (S M C₁ C₂ : ℝ)
    (Kr₁ Kg Kp₁ Kr₂ : ℝ)
    (F₁ F₂ R₁ R₂ P₁ P₂ : List (ComplexDerivativeSlot d) → ℂ)
    (hF₁ : ∀ uv ∈ wordSplits word, F₁ uv.1 = R₁ uv.1 + P₁ uv.1)
    (hF₂ : ∀ uv ∈ wordSplits word, F₂ uv.2 = R₂ uv.2 + P₂ uv.2)
    (hR₁ : ∀ uv ∈ wordSplits word,
      ‖R₁ uv.1‖ ≤ Kr₁ * Real.exp (-(M + C₂) * S))
    (hF₂bound : ∀ uv ∈ wordSplits word,
      ‖F₂ uv.2‖ ≤ Kg * Real.exp (C₂ * S))
    (hP₁bound : ∀ uv ∈ wordSplits word,
      ‖P₁ uv.1‖ ≤ Kp₁ * Real.exp (C₁ * S))
    (hR₂ : ∀ uv ∈ wordSplits word,
      ‖R₂ uv.2‖ ≤ Kr₂ * Real.exp (-(M + C₁) * S))
    (hKr₁ : 0 ≤ Kr₁) (hKg : 0 ≤ Kg) (hKp₁ : 0 ≤ Kp₁) (hKr₂ : 0 ≤ Kr₂) :
    ‖((wordSplits word).map fun uv => F₁ uv.1 * F₂ uv.2).sum -
        ((wordSplits word).map fun uv => P₁ uv.1 * P₂ uv.2).sum‖ ≤
      (2 : ℝ) ^ word.length * (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by
  have hpoint (uv : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))
      (huv : uv ∈ wordSplits word) :
      F₁ uv.1 * F₂ uv.2 - P₁ uv.1 * P₂ uv.2 =
        R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2 := by
    rw [hF₁ uv huv, hF₂ uv huv]
    ring
  have hid :
      ((wordSplits word).map fun uv => F₁ uv.1 * F₂ uv.2).sum -
          ((wordSplits word).map fun uv => P₁ uv.1 * P₂ uv.2).sum =
        ((wordSplits word).map fun uv =>
          R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2).sum := by
    rw [derivTransition_list_sum_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro uv huv
    exact hpoint uv huv
  have hterm : ∀ uv ∈ wordSplits word,
      ‖R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2‖ ≤
        (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by
    intro uv huv
    have hleft : ‖R₁ uv.1 * F₂ uv.2‖ ≤
        Kr₁ * Kg * Real.exp (-M * S) := by
      rw [norm_mul]
      calc
        _ ≤ (Kr₁ * Real.exp (-(M + C₂) * S)) *
            (Kg * Real.exp (C₂ * S)) :=
              mul_le_mul (hR₁ uv huv) (hF₂bound uv huv)
                (norm_nonneg _) (mul_nonneg hKr₁ (Real.exp_nonneg _))
        _ = Kr₁ * Kg * Real.exp (-M * S) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring
    have hright : ‖P₁ uv.1 * R₂ uv.2‖ ≤
        Kp₁ * Kr₂ * Real.exp (-M * S) := by
      rw [norm_mul]
      calc
        _ ≤ (Kp₁ * Real.exp (C₁ * S)) *
            (Kr₂ * Real.exp (-(M + C₁) * S)) :=
              mul_le_mul (hP₁bound uv huv) (hR₂ uv huv)
                (norm_nonneg _) (mul_nonneg hKp₁ (Real.exp_nonneg _))
        _ = Kp₁ * Kr₂ * Real.exp (-M * S) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring
    calc
      _ ≤ ‖R₁ uv.1 * F₂ uv.2‖ + ‖P₁ uv.1 * R₂ uv.2‖ := norm_add_le _ _
      _ ≤ Kr₁ * Kg * Real.exp (-M * S) +
          Kp₁ * Kr₂ * Real.exp (-M * S) := add_le_add hleft hright
      _ = (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by ring
  rw [hid]
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
    ((wordSplits word).map fun uv =>
      ‖R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2‖)
    ((Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S)) (by
      intro x hx
      obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hx
      exact hterm uv huv)
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc] using h

private theorem deriv_weighted_child_jet_norm_le
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (childJet : List (ComplexDerivativeSlot (n + k)) → ℂ)
    {η Kw Kc budget : ℝ} (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc)
    (hscale : 0 ≤ ((T.geometry.determination sign j).scale j z).re)
    (hmargin : budget + 2 * η ≤ c)
    (hweight : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E sign j c qp.1 z‖ ≤ Kw * Real.exp (-(c - η) *
        ((T.geometry.determination sign j).scale j z).re))
    (hchild : ∀ qp ∈ wordSplits word,
      ‖childJet qp.2‖ ≤ Kc * Real.exp (η *
        ((T.geometry.determination sign j).scale j z).re)) :
    ‖((wordSplits word).map fun qp =>
      transitionWeightJet E sign j c qp.1 z * childJet qp.2).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Kc) * Real.exp (-budget *
        ((T.geometry.determination sign j).scale j z).re) := by
  let S := ((T.geometry.determination sign j).scale j z).re
  have hterm : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E sign j c qp.1 z * childJet qp.2‖ ≤
        Kw * Kc * Real.exp (-budget * S) := by
    intro qp hqp
    rw [norm_mul]
    calc
      _ ≤ (Kw * Real.exp (-(c - η) * S)) * (Kc * Real.exp (η * S)) :=
        mul_le_mul (hweight qp hqp) (hchild qp hqp) (norm_nonneg _)
          (mul_nonneg hKw (Real.exp_nonneg _))
      _ = Kw * Kc * Real.exp ((-c + 2 * η) * S) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Kw * Kc * Real.exp (-budget * S) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith) hscale))
          (mul_nonneg hKw hKc)
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
    ((wordSplits word).map fun qp =>
      ‖transitionWeightJet E sign j c qp.1 z * childJet qp.2‖)
    (Kw * Kc * Real.exp (-budget * S)) (by
      intro x hx
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
      exact hterm qp hqp)
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    using h

private theorem deriv_transition_weighted_pair_jet_norm_le
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (a c : ℝ)
    (left right : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    {M G₁ G₂ Kw : ℝ}
    (hS : 0 ≤ ((T.geometry.determination sign j).scale j z).re) (hKw : 0 ≤ Kw)
    (hmargin : M + 2 * (1 / 4 : ℝ) ≤ a + c)
    (hweight : ∀ u ∈ wordSplits word,
      ‖transitionWeightJet E sign j (a + c) u.1 z‖ ≤
        Kw * Real.exp (-((a + c) - 1 / 4) *
          ((T.geometry.determination sign j).scale j z).re))
    (hleft : ∀ u, u.Sublist word → ‖left u‖ ≤
      Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₁))
    (hright : ∀ u, u.Sublist word → ‖right u‖ ≤
      Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₂)) :
    ‖((wordSplits word).map fun uv =>
      transitionWeightJet E sign j (a + c) uv.1 z *
        ((wordSplits uv.2).map fun vw => left vw.1 * right vw.2).sum).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw *
        ((2 : ℝ) ^ word.length * Real.exp (G₁ + G₂))) * Real.exp
          (-M * ((T.geometry.determination sign j).scale j z).re) := by
  let childJet (v : List (ComplexDerivativeSlot (n + k))) :=
    ((wordSplits v).map fun vw => left vw.1 * right vw.2).sum
  have hchild : ∀ uv ∈ wordSplits word,
      ‖childJet uv.2‖ ≤
        ((2 : ℝ) ^ word.length) * Real.exp
          ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re + (G₁ + G₂)) := by
    intro uv huv
    have hterm : ∀ vw ∈ wordSplits uv.2,
        ‖left vw.1 * right vw.2‖ ≤ Real.exp
          ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re + (G₁ + G₂)) := by
      intro vw hvw
      have houter := wordSplits_sublist word uv huv
      have hinner := wordSplits_sublist uv.2 vw hvw
      have hleft' := hleft vw.1 (hinner.1.trans houter.2)
      have hright' := hright vw.2 (hinner.2.trans houter.2)
      rw [norm_mul]
      calc
        _ ≤ Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₁) *
            Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₂) :=
          mul_le_mul hleft' hright' (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp
            ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re + (G₁ + G₂)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hlen : (wordSplits uv.2).length ≤ (2 : ℕ) ^ word.length := by
      rw [wordSplits_card]
      have hsub := (wordSplits_sublist word uv huv).2
      exact Nat.pow_le_pow_right (by omega) hsub.length_le
    have hsum' := list_sum_le_length_mul
      ((wordSplits uv.2).map fun vw => ‖left vw.1 * right vw.2‖)
      (Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
        (G₁ + G₂))) (by
        intro x hx
        obtain ⟨vw, hvw, rfl⟩ := List.mem_map.mp hx
        exact hterm vw hvw)
    have hsum'' :
        ((wordSplits uv.2).map fun vw => ‖left vw.1 * right vw.2‖).sum ≤
          ((wordSplits uv.2).length : ℝ) *
            Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
              (G₁ + G₂)) := by
      simpa only [List.length_map] using hsum'
    calc
      _ ≤ ((wordSplits uv.2).length : ℝ) *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
            (G₁ + G₂)) :=
            (norm_list_sum_le_map _ _).trans hsum''
      _ ≤ ((2 : ℝ) ^ word.length) *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
            (G₁ + G₂)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen)
              (Real.exp_nonneg _)
  let Kc := (2 : ℝ) ^ word.length * Real.exp (G₁ + G₂)
  have hKc : 0 ≤ Kc := by
    dsimp [Kc]
    positivity
  have hchild' : ∀ uv ∈ wordSplits word,
      ‖childJet uv.2‖ ≤
        Kc *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re) := by
    intro uv huv
    calc
      _ ≤ ((2 : ℝ) ^ word.length) *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
            (G₁ + G₂)) := hchild uv huv
      _ = _ := by rw [Real.exp_add]; dsimp [Kc]; ring
  have hweight' : ∀ uv ∈ wordSplits word,
      ‖transitionWeightJet E sign j (a + c) uv.1 z‖ ≤
        Kw * Real.exp (-((a + c) - 1 / 4) *
          ((T.geometry.determination sign j).scale j z).re) := hweight
  have hweighted := deriv_weighted_child_jet_norm_le E sign j (a + c) word z
    childJet hKw hKc hS hmargin hweight' hchild'
  simpa [childJet, Kc, mul_assoc, mul_left_comm, mul_comm] using hweighted

private theorem derivTransition_finite_weighted_expansion_product
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (leftSet rightSet : Finset ℝ)
    (left : leftSet → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (right : rightSet → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    ((wordSplits word).map fun uv =>
      (∑ a ∈ leftSet.attach, ((wordSplits uv.1).map fun vw =>
        transitionWeightJet E sign j a.val vw.1 z * left a vw.2).sum) *
      (∑ c ∈ rightSet.attach, ((wordSplits uv.2).map fun vw =>
        transitionWeightJet E sign j c.val vw.1 z * right c vw.2).sum)).sum =
      ∑ a ∈ leftSet.attach, ∑ c ∈ rightSet.attach,
        ((wordSplits word).map fun uv =>
          transitionWeightJet E sign j (a.val + c.val) uv.1 z *
            ((wordSplits uv.2).map fun vw => left a vw.1 * right c vw.2).sum).sum := by
  have probe_list_sum_finset_comm {ι κ : Type} (l : List ι) (s : Finset κ)
      (f : ι → κ → ℂ) :
      (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map fun x => f x i).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  simp only [Finset.sum_mul_sum, probe_list_sum_finset_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [derivTransition_wordSplits_weight_pair_exchange word
    (fun w => transitionWeightJet E sign j a.val w z)
    (fun w => transitionWeightJet E sign j c.val w z) (left a) (right c)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro uv huv
  rw [Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_add E sign j
    a.val c.val uv.1 hz]

/-- The parent expansion of a transition of a derivative tail: whenever the evaluation
carries the transition's parent label and the fringe uses of its retained children, the
parent jet is the transition remainder plus the weighted child jets. -/
private theorem deriv_transition_parent_expansion_gen
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn S V (E i))
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn S V A E L t H K)
    (hparentLabel : (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈ S.labels)
    (hchildUse : ∀ a : tr.truncation.terms,
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a.val, none, t.band, .fringe⟩ :
        PacketDomainUse m) ∈ S.domainUses)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ} (pointCover : DerivCoversAt (L i) z)
    (bandStart : (A.test i).workingAnchor - S.backstep < z.re)
    (gateReady : H.Ready (A.test i).path z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z =
      tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum := by
  classical
  let parentLabel : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let childLabel := fun a : tr.truncation.terms =>
    PacketLabel.child t.band t.prefixValues a.val
  have hparentDom : z ∈ (L i).domain t.sign parentLabel :=
    pointCover.parent t.sign t.band t.prefixValues hparentLabel hz
  obtain ⟨U, parent, child, rate, hUopen, hUinput, hparentDomain,
      hparentTag, hchildData, hrateDomain, hrateTag, hrem⟩ := tr.local_remainder i z
        ⟨(A.test i).mem_ownerRegion_onTail (L i).room t.sign t.band .fringe bandStart hz,
          bandStart.le, gateReady⟩
  let x := (A.test i).input z
  let parentAt : RepresentativeAt (V.raw t.sign parentLabel)
      ((L i).raw t.sign parentLabel).lift x :=
    ⟨parent, hparentDomain hUinput,
      hparentTag.trans ((L i).lift t.sign t.band t.prefixValues).symm⟩
  have hparentJet := evaluation_jet_at_representative
    ((L i).raw t.sign parentLabel) hparentDom parentAt word
  let termFn : ℝ → ComplexSpace (n + k) → ℂ := fun a y =>
    if ha : a ∈ tr.truncation.terms then
      Complex.exp (-(a : ℂ) * Complex.exp
        ((C.logarithm t.sign t.band t.band).value rate y)) *
        (V.raw t.sign (PacketLabel.child t.band t.prefixValues a)).value
          (child ⟨a, ha⟩) y
    else 0
  have htermSmooth : ∀ a, ∀ ha : a ∈ tr.truncation.terms,
      ContDiffOn ℝ (⊤ : ℕ∞) (termFn a) U := by
    intro a ha
    have hrateU := ((C.logarithm t.sign t.band t.band).smooth rate).mono hrateDomain
    have hphase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => Complex.exp (-(a : ℂ) * Complex.exp
          ((C.logarithm t.sign t.band t.band).value rate y))) U :=
      (contDiffOn_const.mul hrateU.cexp).cexp
    have hchildU := (V.raw t.sign
      (PacketLabel.child t.band t.prefixValues a)).smooth
      (child ⟨a, ha⟩) |>.mono (hchildData ⟨a, ha⟩).1
    simpa [termFn, ha] using hphase.mul hchildU
  let parentFn := (V.raw t.sign parentLabel).value parent
  have hparentSmooth : ContDiffOn ℝ (⊤ : ℕ∞) parentFn U :=
    ((V.raw t.sign parentLabel).smooth parent).mono hparentDomain
  have hPdiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u parentFn) y := by
    intro u y hy
    exact smooth_jets_differentiable parentFn U hUopen hparentSmooth
      u y hy
  have hFdiff : ∀ a, ∀ ha : a ∈ tr.truncation.terms, ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u (termFn a)) y := by
    intro a ha u y hy
    exact smooth_jets_differentiable (termFn a) U hUopen
      (htermSmooth a ha) u y hy
  have hparentJet' :
      ((L i).raw t.sign parentLabel).jet word z =
        complexIndependentJet word
          parentFn x :=
    hparentJet
  have htermSum : ∀ y,
      (∑ a : tr.truncation.terms,
        Complex.exp (-(a.val : ℂ) * Complex.exp
          ((C.logarithm t.sign t.band t.band).value rate y)) *
          (V.raw t.sign (childLabel a)).value (child a) y) =
        ∑ a ∈ tr.truncation.terms, termFn a y := by
    intro y
    calc
      (∑ a : tr.truncation.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value rate y)) *
            (V.raw t.sign (childLabel a)).value (child a) y) =
          ∑ a ∈ tr.truncation.terms.attach,
            Complex.exp (-(a.1 : ℂ) * Complex.exp
              ((C.logarithm t.sign t.band t.band).value rate y)) *
              (V.raw t.sign
                (PacketLabel.child t.band t.prefixValues a.1)).value
                (child a) y := by
            rw [Finset.univ_eq_attach]
      _ = ∑ a ∈ tr.truncation.terms,
            (if ha : a ∈ tr.truncation.terms then termFn a y else 0) := by
            rw [← Finset.sum_attach (s := tr.truncation.terms)]
            apply Finset.sum_congr rfl
            intro a ha
            simp [termFn, ha]
      _ = ∑ a ∈ tr.truncation.terms, termFn a y := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [termFn, ha]
  have hrem' : tr.remainder i word z =
      complexIndependentJet word
        (fun y => parentFn y - ∑ a ∈ tr.truncation.terms, termFn a y) x := by
    rw [hrem word]
    congr 1
    funext y
    rw [htermSum]
  have hremExpand : tr.remainder i word z =
      complexIndependentJet word parentFn x -
        ∑ a ∈ tr.truncation.terms, complexIndependentJet word (termFn a) x := by
    rw [hrem', remainder_jet_expand parentFn
      tr.truncation.terms termFn word U hUopen hPdiff
      (fun a ha u y hy => hFdiff a ha u y hy) x hUinput]
  have htermJet : ∀ a : tr.truncation.terms,
      complexIndependentJet word (termFn a.val) x =
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((L i).raw t.sign (childLabel a)).jet qp.2 z).sum := by
    intro a
    let wf : ComplexSpace (n + k) → ℂ := fun y =>
      Complex.exp (-(a.val : ℂ) * Complex.exp
        ((C.logarithm t.sign t.band t.band).value rate y))
    let cf : ComplexSpace (n + k) → ℂ := fun y =>
      (V.raw t.sign (childLabel a)).value (child a) y
    have hwfSmooth : ContDiffOn ℝ (⊤ : ℕ∞) wf U := by
      dsimp [wf]
      exact (contDiffOn_const.mul
        (((C.logarithm t.sign t.band t.band).smooth rate).mono hrateDomain).cexp).cexp
    have hcfSmooth : ContDiffOn ℝ (⊤ : ℕ∞) cf U := by
      dsimp [cf]
      exact ((V.raw t.sign (childLabel a)).smooth (child a)).mono (hchildData a).1
    have hwfDiff : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u wf) y :=
      fun u y hy => smooth_jets_differentiable wf U hUopen
        hwfSmooth u y hy
    have hcfDiff : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u cf) y :=
      fun u y hy => smooth_jets_differentiable cf U hUopen
        hcfSmooth u y hy
    have hmulJet := complexIndependentJet_mul_all_explicit
      word wf cf U hUopen hwfDiff hcfDiff x hUinput
    have hweightEq := fun u => deriv_transitionWeightJet_eq_rateRepresentative
      t.sign t.band a.val z hz.1 rate (hrateDomain hUinput) hrateTag u
    have hchildEval : ∀ u,
        ((L i).raw t.sign (childLabel a)).jet u z =
          complexIndependentJet u cf x := by
      intro u
      let udom : PacketDomainUse m :=
        ⟨t.sign, childLabel a, none, t.band, .fringe⟩
      have hudom : udom ∈ S.domainUses := hchildUse a
      have hguard : udom.owner.val + 1 = udom.label.1.val ∧ udom.region = .fringe := by
        exact ⟨by simp [udom, childLabel, PacketLabel.child], rfl⟩
      have hdomChild : z ∈ (L i).domain t.sign (childLabel a) :=
        (pointCover.use udom hudom rfl (Or.inr (Or.inl hguard))) hz
      let hrep : RepresentativeAt (V.raw t.sign (childLabel a))
          ((L i).raw t.sign (childLabel a)).lift x :=
        ⟨child a, (hchildData a).1 hUinput, (hchildData a).2⟩
      have hEval := evaluation_jet_at_representative
        ((L i).raw t.sign (childLabel a)) hdomChild hrep u
      simpa [cf, x, hrep] using hEval
    calc
      complexIndependentJet word (termFn a.val) x =
          complexIndependentJet word (fun y => wf y * cf y) x := by
        have hfun : termFn a.val = (fun y => wf y * cf y) := by
          funext y
          simp [termFn, wf, cf, childLabel, a.property]
        rw [hfun]
      _ = ((wordSplits word).map fun qp =>
            complexIndependentJet qp.1 wf x * complexIndependentJet qp.2 cf x).sum :=
          hmulJet
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro qp hqp
        rw [(hweightEq qp.1).symm, (hchildEval qp.2).symm]
  have hsumTerm :
      (∑ a ∈ tr.truncation.terms, complexIndependentJet word (termFn a) x) =
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (childLabel a)).jet qp.2 z).sum := by
    rw [← Finset.sum_attach (s := tr.truncation.terms)]
    apply Finset.sum_congr rfl
    intro a ha
    exact htermJet a
  calc
    ((L i).raw t.sign parentLabel).jet word z =
        complexIndependentJet word
          parentFn x :=
      hparentJet'
    _ = tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (childLabel a)).jet qp.2 z).sum := by
      rw [← hsumTerm, hremExpand]
      exact (sub_add_cancel _ _).symm

/-- The one-slot chain rule: differentiating `exp ∘ h` in one slot direction
multiplies by `exp (h x)` and the slot derivative of `h`. -/
private theorem dExpJet_slot {d : ℕ} (h : ComplexSpace d → ℂ)
    (s₀ : ComplexDerivativeSlot d) {x : ComplexSpace d}
    (hh : DifferentiableAt ℝ h x) :
    complexIndependentJet [s₀] (fun y => Complex.exp (h y)) x
      = Complex.exp (h x) * complexIndependentJet [s₀] h x := by
  have hexp : HasFDerivAt (fun y => Complex.exp (h y))
      ((Complex.exp (h x)) • fderiv ℝ h x) x :=
    hh.hasFDerivAt.cexp
  have hJ : fderiv ℝ h x (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) =
      complexIndependentJet [s₀] h x := rfl
  show fderiv ℝ (fun y => Complex.exp (h y)) x
      (Pi.single s₀.1 (if s₀.2 then Complex.I else 1)) = _
  rw [hexp.fderiv, smul_apply, smul_eq_mul, hJ]

/-- The slot derivative of the phase `exp (−b · exp Λ)`: `b` times the phase
times the slot logarithmic derivative of `Λ`. -/
private theorem dPhaseJet_slot {d : ℕ} (Λ : ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hΛs : ContDiffOn ℝ (⊤ : ℕ∞) Λ U)
    (b : ℝ) (s₀ : ComplexDerivativeSlot d) (x : ComplexSpace d) (hx : x ∈ U) :
    complexIndependentJet [s₀] (fun y => Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) x
      = (b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ x)) *
          (-(Complex.exp (Λ x) * complexIndependentJet [s₀] Λ x)) := by
  have hcexpΛ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Λ y)) U := hΛs.cexp
  have hgc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -(b : ℂ) * Complex.exp (Λ y)) U :=
    contDiffOn_const.mul hcexpΛ
  have hΛx : DifferentiableAt ℝ Λ x := smooth_jets_differentiable Λ U hU hΛs [] x hx
  have hg : DifferentiableAt ℝ (fun y => -(b : ℂ) * Complex.exp (Λ y)) x :=
    smooth_jets_differentiable _ U hU hgc [] x hx
  calc complexIndependentJet [s₀] (fun y => Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) x
      = Complex.exp (-(b : ℂ) * Complex.exp (Λ x)) *
          complexIndependentJet [s₀] (fun y => -(b : ℂ) * Complex.exp (Λ y)) x :=
        dExpJet_slot _ s₀ hg
    _ = Complex.exp (-(b : ℂ) * Complex.exp (Λ x)) *
          (-(b : ℂ) * complexIndependentJet [s₀] (fun y => Complex.exp (Λ y)) x) := by
        rw [complexIndependentJet_const_mul [s₀] (-(b : ℂ)) (fun y => Complex.exp (Λ y)) U hU
          (smooth_jets_differentiable _ U hU hgc)
          (smooth_jets_differentiable _ U hU hcexpΛ) x hx]
    _ = Complex.exp (-(b : ℂ) * Complex.exp (Λ x)) *
          (-(b : ℂ) * (Complex.exp (Λ x) * complexIndependentJet [s₀] Λ x)) := by
        rw [dExpJet_slot Λ s₀ hΛx]
    _ = _ := by ring

/-- Appending one slot to a derivative word differentiates the phase, giving
the word-jet of `b · phase · σ` with `σ` the slot logarithmic derivative. -/
private theorem dPhaseJet_append {d : ℕ} (Λ : ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hΛs : ContDiffOn ℝ (⊤ : ℕ∞) Λ U)
    (b : ℝ) (w : List (ComplexDerivativeSlot d)) (s₀ : ComplexDerivativeSlot d)
    (x : ComplexSpace d) (hx : x ∈ U) :
    complexIndependentJet (w ++ [s₀]) (fun y => Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) x
      = complexIndependentJet w (fun y => (b : ℂ) *
          Complex.exp (-(b : ℂ) * Complex.exp (Λ y)) *
          (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))) x := by
  have hcexpΛ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Λ y)) U := hΛs.cexp
  have hgc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -(b : ℂ) * Complex.exp (Λ y)) U :=
    contDiffOn_const.mul hcexpΛ
  have hphaseC : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) U := hgc.cexp
  have hσC : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => -(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y)) U :=
    (hcexpΛ.mul (smooth_jet_contDiffOn Λ U hU hΛs [s₀])).neg
  have hjets : ∀ u y, y ∈ U → DifferentiableAt ℝ
      (complexIndependentJet u (complexIndependentJet [s₀]
        (fun y => Complex.exp (-(b : ℂ) * Complex.exp (Λ y))))) y := by
    intro u y hy
    have hj := smooth_jets_differentiable _ U hU hphaseC (u ++ [s₀]) y hy
    rwa [← independentJet_append] at hj
  rw [← independentJet_append w [s₀]]
  exact complexIndependentJet_eventuallyEq w _ _ U hU hjets
    (fun y hy => dPhaseJet_slot Λ U hU hΛs b s₀ y hy) x hx

private theorem dPairBlockSwap {α : Type} (A P Q R : List α) :
    (List.append (List.append A P) (List.append Q R)).Perm
      (List.append (List.append A Q) (List.append P R)) := by
  have inner : List.Perm (List.append P (List.append Q R))
      (List.append Q (List.append P R)) := by
    have s1 : List.append P (List.append Q R) = List.append (List.append P Q) R :=
      (List.append_assoc P Q R).symm
    have s2 : List.Perm (List.append (List.append P Q) R)
        (List.append (List.append Q P) R) :=
      List.Perm.append_right R List.perm_append_comm
    have s3 : List.append (List.append Q P) R = List.append Q (List.append P R) :=
      List.append_assoc Q P R
    rw [s1]
    exact s2.trans (by rw [s3])
  have h1 : List.append (List.append A P) (List.append Q R)
      = List.append A (List.append P (List.append Q R)) :=
    List.append_assoc A P (List.append Q R)
  have h2 : List.append (List.append A Q) (List.append P R)
      = List.append A (List.append Q (List.append P R)) :=
    List.append_assoc A Q (List.append P R)
  rw [h1, h2]
  exact List.Perm.append_left A inner

private theorem dSplitsSnoc_perm {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (s₀ : ComplexDerivativeSlot d) :
    (wordSplits (w ++ [s₀])).Perm
      ((wordSplits w).map (fun p => (p.1, p.2 ++ [s₀])) ++
        (wordSplits w).map (fun p => (p.1 ++ [s₀], p.2))) := by
  induction w with
  | nil =>
      simp [wordSplits]
      exact List.Perm.swap _ _ _
  | cons slot rest ih =>
    have e0 := List.Perm.map (fun p => (slot :: p.1, p.2)) ih
    have e1 := List.Perm.map (fun p => (p.1, slot :: p.2)) ih
    simp only [List.cons_append, wordSplits, List.map_append, List.map_map,
      Function.comp_def] at e0 e1 ⊢
    exact (List.Perm.append e0 e1).trans (dPairBlockSwap _ _ _ _)

/-- Splitting a sum over the word splits of a word with one appended slot into the
splits that put the slot on the left factor and those that put it on the right factor. -/
private theorem dSplitsSnoc_sum {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (s₀ : ComplexDerivativeSlot d)
    (f : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) → ℂ) :
    ((wordSplits (w ++ [s₀])).map f).sum =
      ((wordSplits w).map (fun p => f (p.1, p.2 ++ [s₀]))).sum +
        ((wordSplits w).map (fun p => f (p.1 ++ [s₀], p.2))).sum := by
  have hperm := dSplitsSnoc_perm w s₀
  have hmap : List.Perm ((wordSplits (w ++ [s₀])).map f)
      (((wordSplits w).map (fun p => f (p.1, p.2 ++ [s₀]))) ++
        ((wordSplits w).map (fun p => f (p.1 ++ [s₀], p.2)))) := by
    have hcomp : ∀ g : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) →
        List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d),
        List.map f (List.map g (wordSplits w)) =
          List.map (fun p => f (g p)) (wordSplits w) := by
      intro g
      simp only [List.map_map, Function.comp_def]
    have h1 : List.Perm (List.map f (List.map (fun p => (p.1, p.2 ++ [s₀])) (wordSplits w)))
        (List.map (fun p => f (p.1, p.2 ++ [s₀])) (wordSplits w)) :=
      hcomp (fun p => (p.1, p.2 ++ [s₀])) ▸ List.Perm.refl _
    have h2 : List.Perm (List.map f (List.map (fun p => (p.1 ++ [s₀], p.2)) (wordSplits w)))
        (List.map (fun p => f (p.1 ++ [s₀], p.2)) (wordSplits w)) :=
      hcomp (fun p => (p.1 ++ [s₀], p.2)) ▸ List.Perm.refl _
    refine (List.Perm.map f hperm).trans ?_
    rw [List.map_append]
    exact h1.append h2
  have hsum := List.Perm.sum_eq hmap
  simpa [List.sum_append] using hsum

/-! ### Labels, uses and local witnesses of the output transitions -/

/-- A label of the tail side of a fiber pair at the parent level is requested. -/
private theorem deriv_tail_fiber_label_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hq : q ∈ bandsFrom p) (hqj : q ≤ t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩) :
    (t.sign, (⟨t.band.castSucc, pr.1⟩ : PacketLabel m)) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  classical
  have hu : (⟨t.sign, t.band, pr.1,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2)⟩ :
      TransitionRequest m) ∈
      derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t := by
    unfold derivTailTransitions
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨q, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hq, ?_⟩, ?_⟩
    · exact decide_eq_true hqj
    · apply List.mem_map.mpr
      refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
      simp [hpref]
  exact deriv_tail_parent_label_mem T slot σ R ht hu

/-- A label of the symbol side of a fiber pair below the output band is requested. -/
private theorem deriv_symbol_fiber_label_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hqj : q < t.band) (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) :
    (t.sign, (⟨t.band.castSucc, pr.2⟩ : PacketLabel m)) ∈
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
  classical
  have hu : (⟨t.sign, t.band, pr.2,
      lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ :
      TransitionRequest m) ∈ derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q t := by
    unfold derivSymbolTransitions
    simp only [if_neg (ne_of_lt hqj), if_pos hqj, List.nil_append]
    apply List.mem_map.mpr
    refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
    simp [hsym]
  exact deriv_symbol_parent_label_mem T slot σ R q ht hu

/-- The fringe use of a retained child of the derivative tree at an output transition is
requested of the tail. -/
private theorem deriv_output_child_use_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  classical
  have hsource := deriv_source_child_mem T slot σ ha
  unfold derivTailRequest derivChildUses
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨t, ht, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr hsource, rfl⟩⟩

/-- A coordinate below a cutoff stays below the cutoff of the fiber budget lowered by the
other factor's lowest child. -/
private theorem deriv_coord_lt_lowBudget {M L x y b : ℝ}
    (hx : x < max 0 M + 1) (hy : L ≤ y) (hxy : x = b + y) :
    b < max 0 (lowBudget M L) + 1 := by
  have h1 : min 0 L ≤ 0 := min_le_left _ _
  have h2 : min 0 L ≤ L := min_le_right _ _
  have h3 : min 0 L ≤ y := h2.trans hy
  have h4 : b = x - y := by linarith
  have h5 : b < max 0 M + 1 - y := by linarith
  have h6 : max 0 M + 1 - y ≤ max 0 M - min 0 L + 1 := by linarith
  have h7 : b < lowBudget M L + 1 := by
    unfold lowBudget
    linarith
  exact h7.trans_le (by linarith [le_max_right (0 : ℝ) (lowBudget M L)])

/-- The fringe use of a tail-side label of a fiber pair one level below the children of an
output transition is requested, as the child of the fiber transition at the parent level. -/
private theorem deriv_child_fiber_tail_use_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hq : q ∈ bandsFrom p) (hqj : q ≤ t.band)
    {a b c : ℝ} (ha : a < max 0 t.budget + 1)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (hb : b ∈ T.atlas.tree.children t.sign t.band pr.1)
    (hc : c ∈ (symAtlas T.atlas σ q).tree.children t.sign t.band pr.2)
    (hbc : a = b + c) :
    (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.1 b⟩ : PacketLabel m), none, t.band,
      .fringe⟩ : PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  classical
  have hlow : childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2 ≤ c :=
    childLowerBound_le _ _ _ _ hc
  have hbcut : b < max 0 (lowBudget t.budget
      (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2)) + 1 :=
    deriv_coord_lt_lowBudget ha hlow hbc
  have hbtr : b ∈ (sourcePrefixTruncation T.atlas.tree t.sign t.band pr.1
      (lowBudget t.budget
        (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2))).terms :=
    ((sourcePrefixTruncation T.atlas.tree t.sign t.band pr.1
      (lowBudget t.budget
        (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2))).exact_terms b).mpr
      ⟨hb, hbcut⟩
  have hu : (⟨t.sign, t.band, pr.1,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2)⟩ :
      TransitionRequest m) ∈
      derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t := by
    unfold derivTailTransitions
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨q, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hq, ?_⟩, ?_⟩
    · exact decide_eq_true hqj
    · apply List.mem_map.mpr
      refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
      simp [hpref]
  have hchild : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.1 b⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      transitionChildUses T.atlas (⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2)⟩ :
        TransitionRequest m) := by
    unfold transitionChildUses
    exact List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hbtr, rfl⟩
  have hmem : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.1 b⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      (R.transitions.flatMap fun t' =>
        (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t').flatMap
          (transitionChildUses T.atlas)) :=
    List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨_, hu, hchild⟩⟩
  unfold derivTailRequest
  exact List.mem_append_left _ (List.mem_append_right _ hmem)

/-- The fringe use of a symbol-side label of a fiber pair one level below the children of an
output transition is requested of the symbol at a band strictly below the output band. -/
private theorem deriv_child_fiber_symbol_use_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {q : Fin m}
    (hqj : q < t.band)
    {a b c : ℝ} (ha : a < max 0 t.budget + 1)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩)
    (hb : b ∈ T.atlas.tree.children t.sign t.band pr.1)
    (hc : c ∈ (symAtlas T.atlas σ q).tree.children t.sign t.band pr.2)
    (hbc : a = b + c) :
    (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.2 c⟩ : PacketLabel m), none, t.band,
      .fringe⟩ : PacketDomainUse m) ∈
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).domainUses := by
  classical
  have hlow : childLowerBound T.atlas.tree t.sign t.band pr.1 ≤ b :=
    childLowerBound_le _ _ _ _ hb
  have hccut : c < max 0 (lowBudget t.budget
      (childLowerBound T.atlas.tree t.sign t.band pr.1)) + 1 :=
    deriv_coord_lt_lowBudget ha hlow (by linarith)
  have hctr : c ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree t.sign t.band pr.2
      (lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1))).terms :=
    ((sourcePrefixTruncation (symAtlas T.atlas σ q).tree t.sign t.band pr.2
      (lowBudget t.budget
        (childLowerBound T.atlas.tree t.sign t.band pr.1))).exact_terms c).mpr ⟨hc, hccut⟩
  have hu : (⟨t.sign, t.band, pr.2,
      lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ :
      TransitionRequest m) ∈ derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q t := by
    unfold derivSymbolTransitions
    simp only [if_neg (ne_of_lt hqj), if_pos hqj, List.nil_append]
    apply List.mem_map.mpr
    refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
    simp [hsym]
  have hchild : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.2 c⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      transitionChildUses (symAtlas T.atlas σ q) (⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ :
        TransitionRequest m) := by
    unfold transitionChildUses
    exact List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hctr, rfl⟩
  have hmem : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.2 c⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      (R.transitions.flatMap fun t' =>
        (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q t').flatMap
          (transitionChildUses (symAtlas T.atlas σ q))) :=
    List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨_, hu, hchild⟩⟩
  have hfin : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.2 c⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).domainUses := by
    simp only [derivSymbolRequest]
    exact List.mem_append_right _ hmem
  simpa only [requestedTailRequest] using hfin

/-- The fringe use of a symbol-side label of a fiber pair one level below the children of an
output transition is requested of the output band's own symbol, whose transition at the zero
prefix retains it. -/
private theorem deriv_child_fiber_symbol_use_mem_self (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {a b c : ℝ} (ha : a < max 0 t.budget + 1)
    (pr : Space t.band.val × Space t.band.val)
    (hpr1 : pr.1 = t.prefixValues) (hpr2 : pr.2 = 0)
    (hb : b ∈ T.atlas.tree.children t.sign t.band pr.1)
    (hc : c ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band pr.2)
    (hbc : a = b + c) :
    (⟨t.sign, (⟨nextLevel t.band, Fin.snoc pr.2 c⟩ : PacketLabel m), none, t.band,
      .fringe⟩ : PacketDomainUse m) ∈
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).domainUses := by
  classical
  rw [hpr1] at hb
  rw [hpr2] at hc ⊢
  have hlow : childLowerBound T.atlas.tree t.sign t.band t.prefixValues ≤ b :=
    childLowerBound_le _ _ _ _ hb
  have hccut : c < max 0 (lowBudget t.budget
      (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)) + 1 :=
    deriv_coord_lt_lowBudget ha hlow (by linarith)
  have hctr : c ∈ (sourcePrefixTruncation (symAtlas T.atlas σ t.band).tree t.sign t.band 0
      (lowBudget t.budget
        (childLowerBound T.atlas.tree t.sign t.band t.prefixValues))).terms :=
    ((sourcePrefixTruncation (symAtlas T.atlas σ t.band).tree t.sign t.band 0
      (lowBudget t.budget
        (childLowerBound T.atlas.tree t.sign t.band t.prefixValues))).exact_terms c).mpr
      ⟨hc, hccut⟩
  have hu : (⟨t.sign, t.band, 0,
      lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ :
      TransitionRequest m) ∈ derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π t.band t := by
    simp [derivSymbolTransitions]
  have hchild : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc 0 c⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      transitionChildUses (symAtlas T.atlas σ t.band) (⟨t.sign, t.band, 0,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ :
        TransitionRequest m) := by
    unfold transitionChildUses
    exact List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hctr, rfl⟩
  have hmem : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc 0 c⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      (R.transitions.flatMap fun t' =>
        (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π t.band t').flatMap
          (transitionChildUses (symAtlas T.atlas σ t.band))) :=
    List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨_, hu, hchild⟩⟩
  have hfin : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc 0 c⟩ : PacketLabel m), none,
      t.band, .fringe⟩ : PacketDomainUse m) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R).domainUses := by
    simp only [derivSymbolRequest]
    exact List.mem_append_right _ hmem
  simpa only [requestedTailRequest] using hfin

/-- A domain use of a label one level above its owner puts a point of the owner's fringe in
the label's domain. -/
private theorem deriv_eval_level_domain
    {S : PacketRequest m n k b} {W₀ : PacketRequest m n k b}
    {T₀ : PacketTest F n b W₀} {E₀ : PacketEvaluation C T₀}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E₀)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {band : Fin m}
    (hlev : d.val = band.val + 1)
    (hu : (⟨sign, (⟨d, μ⟩ : PacketLabel m), none, band, .fringe⟩ :
      PacketDomainUse m) ∈ S.domainUses)
    {z : ℂ} (pointCover : DerivCoversAt L z)
    (hz : z ∈ (T₀.geometry.room sign band).fringe) :
    z ∈ L.domain sign ⟨d, μ⟩ := by
  let u : PacketDomainUse m := ⟨sign, (⟨d, μ⟩ : PacketLabel m), none, band, .fringe⟩
  refine pointCover.use u hu rfl (Or.inr (Or.inl ⟨?_, rfl⟩)) ?_
  · show band.val + 1 = (⟨d, μ⟩ : PacketLabel m).1.val
    rw [hlev]
  · exact hz

/-- A selected representative of a tail raw at any level, at the level's lift. -/
private noncomputable def deriv_evaluation_level_representativeAt
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E₀ : PacketEvaluation C T₀} (L : TailEvalOn S V E₀)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (z : ℂ)
    (hz : z ∈ L.domain sign ⟨d, μ⟩) :
    RepresentativeAt (V.raw sign ⟨d, μ⟩) (dLevelLift E₀ sign d) (T₀.input z) := by
  let r := deriv_evaluation_representativeAt L sign ⟨d, μ⟩ z hz
  exact ⟨r.representative, r.contains, r.same_lift.trans (dTail_raw_lift L sign d μ)⟩

/-- The selected local data of one output transition of the derivative tail: a common open
neighbourhood of the input, representatives of the parent, of every retained child and of the
band's logarithm, at the evaluation's lifts. -/
private structure DerivOutputLocalWitness {R : PacketRequest m n k b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    (t : TransitionRequest m)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) where
  region : Set (ComplexSpace (n + k))
  parent : ((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).Representative
  child : ∀ a : τ.terms,
    ((derivAtlas T slot σ).raw t.sign
      (PacketLabel.child t.band t.prefixValues a.val)).Representative
  rate : (C.logarithm t.sign t.band t.band).Representative
  region_open : IsOpen region
  input_mem : (A.test i).input z ∈ region
  parent_domain : region ⊆
    ((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent
  parent_tag : ((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent =
    (E i).lift t.sign t.band
  child_data : ∀ a, region ⊆
      ((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).domain (child a) ∧
    ((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift
  rate_domain : region ⊆ (C.logarithm t.sign t.band t.band).domain rate
  rate_tag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band

/-- A selected representative of the parent of an output transition. -/
private theorem deriv_output_parent_rep_nonempty (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    Nonempty (RepresentativeAt ((derivAtlas T slot σ).raw t.sign
      ⟨t.band.castSucc, t.prefixValues⟩) ((E i).lift t.sign t.band)
      ((A.test i).input z)) := by
  classical
  have hparLabel : (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels :=
    deriv_tail_parent_label_mem T slot σ R ht (u := ⟨t.sign, t.band, t.prefixValues,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
        t.sign t.band 0)⟩) List.mem_cons_self
  have hzdom : z ∈ (L i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
    tailCover.parent t.sign t.band t.prefixValues hparLabel hz
  have htailRep : RepresentativeAt (T.atlas.raw t.sign
      ⟨t.band.castSucc, t.prefixValues⟩) ((E i).lift t.sign t.band) ((A.test i).input z) := by
    let r := deriv_evaluation_level_representativeAt (L i) t.sign t.band.castSucc
      t.prefixValues z hzdom
    exact ⟨r.representative, r.contains,
      r.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)⟩
  have hproducts : ∀ q, q ∈ bandsFrom p →
      RepresentativeAt (liftedRawProduct (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign t.band.castSucc t.prefixValues)
        ((E i).lift t.sign t.band) ((A.test i).input z) := by
    intro q hq
    refine deriv_mixedProduct_representativeAt T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues ((E i).lift t.sign t.band) ((A.test i).input z) ?_ ?_
    · intro u hu
      have hlab := deriv_tail_fiber_label_mem T slot σ R ht hq
        (le_of_lt (show q < t.band from hu.1)) u.val u.property hu.2
      have hz' : z ∈ (L i).domain t.sign ⟨t.band.castSucc, u.val.1⟩ :=
        tailCover.parent t.sign t.band u.val.1 hlab hz
      let r := deriv_evaluation_level_representativeAt (L i) t.sign t.band.castSucc
        u.val.1 z hz'
      exact ⟨r.representative, r.contains,
        r.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)⟩
    · intro u hu
      have hsyme : (σ q (mem_bandsFrom hq)).atlas = symAtlas T.atlas σ q := by
        simp [symAtlas, mem_bandsFrom hq]
      by_cases hqj : q < t.band
      · have hlab := deriv_symbol_fiber_label_mem T slot σ R ht hqj u.val u.property hu
        have hz' : z ∈ (Ls i q (mem_bandsFrom hq)).domain t.sign
            ⟨t.band.castSucc, u.val.2⟩ :=
          (symbolsCover q (mem_bandsFrom hq)).parent t.sign t.band u.val.2 hlab hz
        let r := deriv_evaluation_level_representativeAt (Ls i q (mem_bandsFrom hq)) t.sign
          t.band.castSucc u.val.2 z hz'
        refine RepresentativeAt.cast ?_ ⟨r.representative, r.contains, ?_⟩
        · exact congrArg (fun V => V.raw t.sign ⟨t.band.castSucc, u.val.2⟩) hsyme
        · exact r.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)
      · have hqe : q = t.band := le_antisymm (Fin.le_def.mp hu.1) (le_of_not_gt hqj)
        subst hqe
        have hqz : u.val.2 = 0 := by
          funext l
          exact hu.2 l
        have huSym : (⟨t.sign, t.band, 0,
            lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band
              t.prefixValues)⟩ : TransitionRequest m) ∈
            derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π t.band t := by
          simp [derivSymbolTransitions]
        have hlab : (t.sign, (⟨t.band.castSucc, (0 : Space t.band.val)⟩ : PacketLabel m)) ∈
            (requestedTailRequest t.band
              (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).labels :=
          deriv_symbol_parent_label_mem T slot σ R t.band ht huSym
        have hz' : z ∈ (Ls i t.band (mem_bandsFrom hq)).domain t.sign
            ⟨t.band.castSucc, u.val.2⟩ := by
          have h' := (symbolsCover t.band (mem_bandsFrom hq)).parent t.sign t.band 0 hlab hz
          rw [hqz]
          exact h'
        let r := deriv_evaluation_level_representativeAt (Ls i t.band (mem_bandsFrom hq)) t.sign
          t.band.castSucc u.val.2 z hz'
        refine RepresentativeAt.cast ?_ ⟨r.representative, r.contains, ?_⟩
        · exact congrArg (fun V => V.raw t.sign ⟨t.band.castSucc, u.val.2⟩) hsyme
        · exact r.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)
  obtain ⟨r⟩ := derivRaw_representativeAt T.atlas (symAtlas T.atlas σ) p π slot t.sign
    ⟨t.band.castSucc, t.prefixValues⟩ ((E i).lift t.sign t.band) ((A.test i).input z)
    htailRep hproducts
  exact ⟨r.cast ((derivAtlas_spec T slot σ).2.2.2 t.sign
    ⟨t.band.castSucc, t.prefixValues⟩).symm⟩

/-- The fiber pair of a product at the children's level, split into a pair at the parent's
level and the two last coordinates. -/
private theorem deriv_child_fiber_split {t : TransitionRequest m} {a : ℝ} {q : Fin m}
    {u : RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign
      t.band.succ (Fin.snoc t.prefixValues a)} :
    (Fin.init u.val.1, Fin.init u.val.2) ∈
        rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ q).tree t.sign
          (Nat.le_of_lt t.band.isLt) t.prefixValues ∧
      u.val.1 (Fin.last t.band.val) ∈ T.atlas.tree.children t.sign t.band (Fin.init u.val.1) ∧
      u.val.2 (Fin.last t.band.val) ∈
        (symAtlas T.atlas σ q).tree.children t.sign t.band (Fin.init u.val.2) ∧
      u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = a := by
  have huprop : u.val ∈ rawProductFiberFinset (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign t.band.succ (Fin.snoc t.prefixValues a) :=
    u.property
  have hrepr : (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last t.band.val)),
      Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last t.band.val))) = u.val :=
    Prod.ext (Fin.snoc_init_self _) (Fin.snoc_init_self _)
  have hmain := (deriv_rawPrefixProductFiber_snoc_iff_local T.atlas.tree
    (symAtlas T.atlas σ q).tree t.sign t.band t.prefixValues a
    (Nat.succ_le_of_lt t.band.isLt) (Fin.init u.val.1) (Fin.init u.val.2)
    (u.val.1 (Fin.last t.band.val)) (u.val.2 (Fin.last t.band.val)))
  have huprop' : (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last t.band.val)),
      Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last t.band.val))) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ q).tree t.sign
        (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues a) := by
    rw [hrepr]
    simpa [rawProductFiberFinset, Set.Finite.mem_toFinset, weightFamily, prefixFamily]
      using huprop
  exact hmain.mp huprop'

/-- A selected representative of a retained child of the derivative tree. -/
private theorem deriv_output_child_rep_nonempty (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    Nonempty (RepresentativeAt ((derivAtlas T slot σ).raw t.sign
      (PacketLabel.child t.band t.prefixValues a)) (deriv_childLift (E i) t.sign t.band)
      ((A.test i).input z)) := by
  classical
  have ha' : a < max 0 t.budget + 1 :=
    ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues
      t.budget).exact_terms a).mp ha |>.2
  have hlift : dLevelLift (E i) t.sign (nextLevel t.band) =
      deriv_childLift (E i) t.sign t.band := by
    unfold dLevelLift deriv_childLift
    have hval : ((nextLevel t.band : Fin (m + 1)) : ℕ) = t.band.val + 1 := rfl
    rw [hval]
  have htail : RepresentativeAt (T.atlas.raw t.sign
      (PacketLabel.child t.band t.prefixValues a)) (deriv_childLift (E i) t.sign t.band)
      ((A.test i).input z) := by
    have huse := deriv_output_childUse_mem T slot σ R ht ha
    have hzdom := deriv_eval_child_domain (pointCover := tailCover) (L i) t.sign t.band t.prefixValues a z huse hz
    exact deriv_evaluation_child_representativeAt (L i) t.sign t.band t.prefixValues a z hzdom
  have hproducts : ∀ q, q ∈ (bandsFrom p).toList.filter
      (fun q => q.val < (PacketLabel.child t.band t.prefixValues a).1.val) →
      RepresentativeAt (liftedRawProduct (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign
        (PacketLabel.child t.band t.prefixValues a).1
        (PacketLabel.child t.band t.prefixValues a).2)
        (deriv_childLift (E i) t.sign t.band) ((A.test i).input z) := by
    intro q hq
    have hqbands : q ∈ bandsFrom p := Finset.mem_toList.mp (List.mem_filter.mp hq).1
    have hqlt : q.val < t.band.val + 1 := by
      have h := of_decide_eq_true (List.mem_filter.mp hq).2
      simpa [PacketLabel.child] using h
    have hqle : q ≤ t.band := Fin.le_def.mpr (by omega)
    have hqp : p ≤ q := mem_bandsFrom hqbands
    have hsyme : (σ q hqp).atlas = symAtlas T.atlas σ q := by
      simp [symAtlas, hqp]
    refine deriv_mixedProduct_representativeAt T.atlas (symAtlas T.atlas σ) p π q t.sign
      (PacketLabel.child t.band t.prefixValues a).1
      (PacketLabel.child t.band t.prefixValues a).2
      (deriv_childLift (E i) t.sign t.band) ((A.test i).input z) ?_ ?_
    · intro u h
      obtain ⟨hpr', hb, hc, hbc⟩ :=
        deriv_child_fiber_split (t := t) (a := a) (q := q) (u := u)
      have hpref : UnderPrefix p π ⟨t.band.castSucc, Fin.init u.val.1⟩ := by
        refine ⟨Fin.le_def.mp hp, fun l => ?_⟩
        exact h.2.2 l
      have hpr'' : (Fin.init u.val.1, Fin.init u.val.2) ∈ mixedFiber T.atlas
          (symAtlas T.atlas σ) p π q t.sign t.band.castSucc t.prefixValues := by
        simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset, weightFamily,
          prefixFamily] using hpr'
      have huse := deriv_child_fiber_tail_use_mem T slot σ R ht hqbands hqle ha'
        (Fin.init u.val.1, Fin.init u.val.2) hpr'' hpref hb hc hbc.symm
      have hzdom := deriv_eval_level_domain (pointCover := tailCover) (L i) (d := nextLevel t.band)
        (μ := Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last t.band.val)))
        (band := t.band) (by simp [nextLevel]) huse hz
      let r := deriv_evaluation_level_representativeAt (L i) t.sign (nextLevel t.band)
        (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last t.band.val))) z hzdom
      have hlabEq : (⟨nextLevel t.band, Fin.snoc (Fin.init u.val.1)
          (u.val.1 (Fin.last t.band.val))⟩ : PacketLabel m)
          = ⟨(PacketLabel.child t.band t.prefixValues a).1, u.val.1⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self u.val.1))
      exact RepresentativeAt.cast
        (congrArg (fun lab : PacketLabel m => T.atlas.raw t.sign lab) hlabEq)
        ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
    · intro u h
      obtain ⟨hpr', hb, hc, hbc⟩ :=
        deriv_child_fiber_split (t := t) (a := a) (q := q) (u := u)
      by_cases hqj : q < t.band
      · have hsym : UnderPrefix q 0 ⟨t.band.castSucc, Fin.init u.val.2⟩ := by
          refine ⟨Fin.le_def.mp (le_of_lt hqj), fun l => ?_⟩
          exact h.2 l
        have hpr'' : (Fin.init u.val.1, Fin.init u.val.2) ∈ mixedFiber T.atlas
            (symAtlas T.atlas σ) p π q t.sign t.band.castSucc t.prefixValues := by
          simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset, weightFamily,
          prefixFamily] using hpr'
        have huse := deriv_child_fiber_symbol_use_mem T slot σ R ht hqj ha'
          (Fin.init u.val.1, Fin.init u.val.2) hpr'' hsym hb hc hbc.symm
        have hzdom := deriv_eval_level_domain (pointCover := (symbolsCover q hqp)) (Ls i q hqp) (d := nextLevel t.band)
          (μ := Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last t.band.val)))
          (band := t.band) (by simp [nextLevel]) huse hz
        let r := deriv_evaluation_level_representativeAt (Ls i q hqp) t.sign (nextLevel t.band)
          (Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last t.band.val))) z hzdom
        have hlabEq : (⟨nextLevel t.band, Fin.snoc (Fin.init u.val.2)
            (u.val.2 (Fin.last t.band.val))⟩ : PacketLabel m)
            = ⟨(PacketLabel.child t.band t.prefixValues a).1, u.val.2⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self u.val.2))
        refine RepresentativeAt.cast (congrArg (fun V => V.raw t.sign
          ⟨(PacketLabel.child t.band t.prefixValues a).1, u.val.2⟩) hsyme) ?_
        exact RepresentativeAt.cast
          (congrArg (fun lab : PacketLabel m => (σ q hqp).atlas.raw t.sign lab) hlabEq)
          ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
      · have hqz : q = t.band := le_antisymm hqle (le_of_not_gt hqj)
        subst hqz
        have hinit2 : Fin.init u.val.2 = 0 := by
          funext l
          exact h.2 l
        have hsum : Fin.init u.val.1 + Fin.init u.val.2 = t.prefixValues := by
          have hu := hpr'.2.2
          simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset,
            rawPrefixProductFiber] using hu
        have hpr1 : Fin.init u.val.1 = t.prefixValues := by
          rw [hinit2, add_zero] at hsum
          exact hsum
        have huse0 := deriv_child_fiber_symbol_use_mem_self T slot σ R ht ha'
          (Fin.init u.val.1, Fin.init u.val.2) hpr1 hinit2 hb hc hbc.symm
        have huse : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc (0 : Space t.band.val)
            (u.val.2 (Fin.last t.band.val))⟩ : PacketLabel m), none, t.band, .fringe⟩ :
            PacketDomainUse m) ∈
            (requestedTailRequest t.band
              (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).domainUses := by
          simpa [hinit2] using huse0
        have hzdom := deriv_eval_level_domain (pointCover := (symbolsCover t.band hqp)) (Ls i t.band hqp) (d := nextLevel t.band)
          (μ := Fin.snoc 0 (u.val.2 (Fin.last t.band.val)))
          (band := t.band) (by simp [nextLevel]) huse hz
        let r := deriv_evaluation_level_representativeAt (Ls i t.band hqp) t.sign
          (nextLevel t.band) (Fin.snoc 0 (u.val.2 (Fin.last t.band.val))) z hzdom
        have hsn : Fin.snoc (0 : Space t.band.val) (u.val.2 (Fin.last t.band.val)) = u.val.2 := by
          rw [← hinit2]
          exact Fin.snoc_init_self u.val.2
        have hlabEq : (⟨nextLevel t.band, Fin.snoc 0 (u.val.2 (Fin.last t.band.val))⟩ :
            PacketLabel m) = ⟨(PacketLabel.child t.band t.prefixValues a).1, u.val.2⟩ :=
          Sigma.ext rfl (heq_of_eq hsn)
        refine RepresentativeAt.cast (congrArg (fun V => V.raw t.sign
          ⟨(PacketLabel.child t.band t.prefixValues a).1, u.val.2⟩) hsyme) ?_
        exact RepresentativeAt.cast
          (congrArg (fun lab : PacketLabel m => (σ t.band hqp).atlas.raw t.sign lab) hlabEq)
          ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
  obtain ⟨r⟩ := derivRaw_representativeAt_filtered T.atlas (symAtlas T.atlas σ) p π slot
    t.sign (PacketLabel.child t.band t.prefixValues a) (deriv_childLift (E i) t.sign t.band)
    ((A.test i).input z) htail hproducts
  exact ⟨r.cast ((derivAtlas_spec T slot σ).2.2.2 t.sign
    (PacketLabel.child t.band t.prefixValues a)).symm⟩

set_option maxHeartbeats 1000000 in
/-- The local data of one output transition: representatives of the parent, of every retained
child and of the band's logarithm over one common open neighbourhood of the input. -/
private theorem deriv_output_local_witness_nonempty (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues
      t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    Nonempty (DerivOutputLocalWitness T slot σ (L := L')
      (t := t) (τ := τ) (i := i) (z := z) (hz := hz)) := by
  classical
  let parentData := Classical.choice
    (deriv_output_parent_rep_nonempty (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hz)
  let childData : ∀ a : τ.terms, RepresentativeAt ((derivAtlas T slot σ).raw t.sign
      (PacketLabel.child t.band t.prefixValues a.val)) (deriv_childLift (E i) t.sign t.band)
      ((A.test i).input z) := fun a => by
    have ha : a.val ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
        t.prefixValues t.budget).terms := by
      rw [← hτ]
      exact a.property
    exact Classical.choice
      (deriv_output_child_rep_nonempty (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp ha hz)
  obtain ⟨Urate, room, -, hUrate, hroomLift, hroomCover⟩ :=
    Hilbert16.PacketCalculus.bandMonomial_local_coverage (E i) t.sign t.band
      (0 : Space m) z hz.1
  let childDom : ℝ → Set (ComplexSpace (n + k)) := fun a =>
    if ha : a ∈ (τ.terms : Set ℝ) then
      ((derivAtlas T slot σ).raw t.sign (PacketLabel.child t.band t.prefixValues a)).domain
        (childData ⟨a, by simpa using ha⟩).representative
    else Set.univ
  let region : Set (ComplexSpace (n + k)) :=
    (((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain
        parentData.representative ∩ (⋂ a ∈ (τ.terms : Set ℝ), childDom a)) ∩ room.domain
  have hparentOpen : IsOpen (((derivAtlas T slot σ).raw t.sign
      ⟨t.band.castSucc, t.prefixValues⟩).domain parentData.representative) :=
    ((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain_open
      parentData.representative
  have hchildOpen : IsOpen (⋂ a ∈ (τ.terms : Set ℝ), childDom a) :=
    Set.Finite.isOpen_biInter τ.terms.finite_toSet fun a ha => by
      dsimp only [childDom]
      rw [dif_pos ha]
      exact ((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a)).domain_open
          (childData ⟨a, by simpa using ha⟩).representative
  have hregionOpen : IsOpen region :=
    (hparentOpen.inter hchildOpen).inter room.domain_open
  have hinput : (A.test i).input z ∈ region :=
    ⟨⟨parentData.contains,
      Set.mem_iInter₂.mpr fun a ha => by
        dsimp only [childDom]
        rw [dif_pos ha]
        exact (childData ⟨a, by simpa using ha⟩).contains⟩,
      hroomCover z ⟨hUrate, hz.1⟩⟩
  refine ⟨{ region := region
            parent := parentData.representative
            child := fun a => (childData a).representative
            rate := room.logarithm t.band
            region_open := hregionOpen
            input_mem := hinput
            parent_domain := fun x hx => hx.1.1
            parent_tag := parentData.same_lift
            child_data := ?_
            rate_domain := ?_
            rate_tag := ?_ }⟩
  · intro a
    refine ⟨fun x hx => ?_, ?_⟩
    · have hx' := Set.mem_iInter₂.mp hx.1.2 a.val (by simpa using a.property)
      dsimp only [childDom] at hx'
      rwa [dif_pos (by simpa using a.property)] at hx'
    · exact (childData a).same_lift.trans
        (deriv_tailEvalOn_child_lift (L' i) t.sign t.band t.prefixValues a.val).symm
  · intro x hx
    exact ((CurrentRoom.mem_domain room x).mp hx.2).1 t.band
  · exact (room.logarithm_lift t.band).trans hroomLift

/-- The output remainder jet splits into the parent value jet minus the weighted child
value jets. The weight jet is the transition weight at the witness logarithm. -/
private theorem deriv_output_remainder_split
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L')
      (t := t) (τ := τ) (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      complexIndependentJet word
        (((derivAtlas T slot σ).raw t.sign
          ⟨t.band.castSucc, t.prefixValues⟩).value w.parent)
        ((A.test i).input z) -
      ∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            complexIndependentJet qp.2
              (((derivAtlas T slot σ).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
              ((A.test i).input z)).sum := by
  classical
  let U := w.region
  let x := (A.test i).input z
  let parentFn := ((derivAtlas T slot σ).raw t.sign
    ⟨t.band.castSucc, t.prefixValues⟩).value w.parent
  let phaseFn (a : ℝ) : ComplexSpace (n + k) → ℂ := fun y =>
    Complex.exp (-(a : ℂ) * Complex.exp
      ((C.logarithm t.sign t.band t.band).value w.rate y))
  let termFn (a : ℝ) : ComplexSpace (n + k) → ℂ := fun y =>
    if ha : a ∈ τ.terms then
      phaseFn a y * ((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a)).value (w.child ⟨a, ha⟩) y
    else 0
  have hparentSmooth : ContDiffOn ℝ (⊤ : ℕ∞) parentFn U :=
    (((derivAtlas T slot σ).raw t.sign
      ⟨t.band.castSucc, t.prefixValues⟩).smooth w.parent).mono w.parent_domain
  have hparentDiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u parentFn) y := by
    intro u y hy
    exact smooth_jets_differentiable parentFn U w.region_open hparentSmooth u y hy
  have htermSmooth : ∀ a, ∀ ha : a ∈ τ.terms,
      ContDiffOn ℝ (⊤ : ℕ∞) (termFn a) U := by
    intro a ha
    let childFn := ((derivAtlas T slot σ).raw t.sign
      (PacketLabel.child t.band t.prefixValues a)).value (w.child ⟨a, ha⟩)
    have hrateSmooth := ((C.logarithm t.sign t.band t.band).smooth w.rate).mono
      w.rate_domain
    have hphase : ContDiffOn ℝ (⊤ : ℕ∞) (phaseFn a) U := by
      dsimp [phaseFn]
      exact (contDiffOn_const.mul hrateSmooth.cexp).cexp
    have hchild : ContDiffOn ℝ (⊤ : ℕ∞) childFn U := by
      dsimp [childFn]
      exact (((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a)).smooth (w.child ⟨a, ha⟩)).mono
        (w.child_data ⟨a, ha⟩).1
    simpa [termFn, phaseFn, childFn, ha] using hphase.mul hchild
  have htermDiff : ∀ a, ∀ ha : a ∈ τ.terms, ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u (termFn a)) y := by
    intro a ha u y hy
    exact smooth_jets_differentiable (termFn a) U w.region_open
      (htermSmooth a ha) u y hy
  have htermSum : ∀ y,
      (∑ a : τ.terms,
        Complex.exp (-(a.val : ℂ) * Complex.exp
          ((C.logarithm t.sign t.band t.band).value w.rate y)) *
          ((derivAtlas T slot σ).raw t.sign
            (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) y) =
        ∑ a ∈ τ.terms, termFn a y := by
    intro y
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (s := τ.terms)]
    apply Finset.sum_congr rfl
    intro a ha
    simp [termFn, phaseFn, ha]
  have htermJet : ∀ a : τ.terms,
      complexIndependentJet word (termFn a.val) x =
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            complexIndependentJet qp.2
              (((derivAtlas T slot σ).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a)) x).sum := by
    intro a
    let childFn := ((derivAtlas T slot σ).raw t.sign
      (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a)
    have hrateSmooth := ((C.logarithm t.sign t.band t.band).smooth w.rate).mono
      w.rate_domain
    have hphaseSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (phaseFn a.val) U := by
      dsimp [phaseFn]
      exact (contDiffOn_const.mul hrateSmooth.cexp).cexp
    have hchildSmooth : ContDiffOn ℝ (⊤ : ℕ∞) childFn U := by
      dsimp [childFn]
      exact (((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).smooth (w.child a)).mono
        (w.child_data a).1
    have hphaseDiff : ∀ u y, y ∈ U →
        DifferentiableAt ℝ (complexIndependentJet u (phaseFn a.val)) y := by
      intro u y hy
      exact smooth_jets_differentiable (phaseFn a.val) U w.region_open
        hphaseSmooth u y hy
    have hchildDiff : ∀ u y, y ∈ U →
        DifferentiableAt ℝ (complexIndependentJet u childFn) y := by
      intro u y hy
      exact smooth_jets_differentiable childFn U w.region_open hchildSmooth u y hy
    have hmul := complexIndependentJet_mul_all_explicit word (phaseFn a.val) childFn
      U w.region_open hphaseDiff hchildDiff x w.input_mem
    have hweightEq (u : List (ComplexDerivativeSlot (n + k))) :
        transitionWeightJet (E i) t.sign t.band a.val u z =
          complexIndependentJet u (phaseFn a.val) x :=
      deriv_transitionWeightJet_eq_rateRepresentative t.sign t.band a.val z hz.1
        w.rate (w.rate_domain w.input_mem) w.rate_tag u
    calc
      complexIndependentJet word (termFn a.val) x =
          complexIndependentJet word (fun y => phaseFn a.val y * childFn y) x := by
        congr 1
        funext y
        simp [termFn, phaseFn, childFn, a.property]
      _ = ((wordSplits word).map fun qp =>
            complexIndependentJet qp.1 (phaseFn a.val) x *
              complexIndependentJet qp.2 childFn x).sum := hmul
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro qp _
        rw [(hweightEq qp.1).symm]
  have hjetExpand := remainder_jet_expand parentFn τ.terms termFn word U
    w.region_open hparentDiff (fun a ha u y hy => htermDiff a ha u y hy)
  calc
    complexIndependentJet word (fun y => parentFn y -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate y)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) y) x
        = complexIndependentJet word
            (fun y => parentFn y - ∑ a ∈ τ.terms, termFn a y) x := by
              congr 1
              funext y
              rw [htermSum]
    _ = complexIndependentJet word parentFn x -
        ∑ a ∈ τ.terms, complexIndependentJet word (termFn a) x :=
          hjetExpand x w.input_mem
    _ = complexIndependentJet word parentFn x -
        ∑ a : τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              complexIndependentJet qp.2
                (((derivAtlas T slot σ).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a)) x).sum := by
          congr 1
          rw [← Finset.sum_attach (s := τ.terms)]
          apply Finset.sum_congr rfl
          intro a _
          exact htermJet a

/-- Casting a representative along an equality of lifted functions casts its selected
representative. -/
private theorem dRep_cast_representative {d : ℕ} {g g' : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (heq : g = g') (r : RepresentativeAt g lift x) :
    (r.cast heq).representative = heq ▸ r.representative := by
  cases heq
  rfl

/-- Ambient jets survive the cast of a representative to an equal lifted function. -/
private theorem dCast_jet {d : ℕ} {g g' : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (heq : g = g') (r : RepresentativeAt g lift x)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g'.value (r.cast heq).representative) x =
      complexIndependentJet word (g.value r.representative) x := by
  rw [dRep_cast_representative heq r]
  exact (dFn_jet_cast heq r.representative word x).symm

set_option maxHeartbeats 2000000 in
/-- One mixed band of the output parent, read on the tail and symbol requests.
The fiber labels lie in those requests, so the product jet is the Leibniz sum of the
factor jets. -/
private theorem deriv_output_band_product_jet
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    {q : Fin m} (hq : p ≤ q) (hql : q.val < t.band.val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ r : RepresentativeAt
        (dPiece T slot σ t.sign ⟨t.band.castSucc, t.prefixValues⟩ q)
        ((E i).lift t.sign t.band) ((A.test i).input z),
      complexIndependentJet word
        ((dPiece T slot σ t.sign ⟨t.band.castSucc, t.prefixValues⟩ q).value r.representative)
        ((A.test i).input z) =
        dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
          t.prefixValues q word z := by
  classical
  let d : Fin (m + 1) := t.band.castSucc
  let μ : Space d.val := t.prefixValues
  let x := (A.test i).input z
  let lift := (E i).lift t.sign t.band
  have hqmem : q ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  have hqlt : q < t.band := Fin.lt_def.mpr hql
  have hqld : q.val < d.val := hql
  have hsyme : (σ q hq).atlas = symAtlas T.atlas σ q := by
    simp [symAtlas, mem_bandsFrom hqmem]
  let leftAt : ∀ u : RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ,
      RepresentativeAt ((weightFamily T.atlas p π q).raw t.sign ⟨d, u.val.1⟩) lift x :=
    fun u => deriv_weightFamily_representativeAt_of T.atlas p π q t.sign ⟨d, u.val.1⟩
      lift x fun hcond =>
        let hlab := deriv_tail_fiber_label_mem T slot σ R ht hqmem (le_of_lt hqlt)
          u.val u.property hcond.2
        let hz' := tailCover.parent t.sign t.band u.val.1 hlab hz
        let r := deriv_evaluation_level_representativeAt (L i) t.sign d u.val.1 z hz'
        ⟨r.representative, r.contains,
          r.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)⟩
  let rightAt : ∀ u : RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ,
      RepresentativeAt
        ((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign ⟨d, u.val.2⟩) lift x :=
    fun u => deriv_prefixFamily_representativeAt_of (symAtlas T.atlas σ q) q t.sign
      ⟨d, u.val.2⟩ lift x fun hU =>
        let hlab := deriv_symbol_fiber_label_mem T slot σ R ht hqlt u.val u.property hU
        let hz' := (symbolsCover q hq).parent t.sign t.band u.val.2 hlab hz
        let r := deriv_evaluation_level_representativeAt (Ls i q hq) t.sign d u.val.2 z hz'
        let rLift : RepresentativeAt (((σ q hq).atlas).raw t.sign ⟨d, u.val.2⟩) lift x :=
          ⟨r.representative, r.contains,
            r.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)⟩
        RepresentativeAt.cast
          (congrArg (fun V => V.raw t.sign ⟨d, u.val.2⟩) hsyme) rLift
  let Rraw : RawProductRepresentative (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ := {
    lift := lift
    left := fun u => (leftAt u).representative
    right := fun u => (rightAt u).representative
    left_lift := fun u => (leftAt u).same_lift
    right_lift := fun u => (rightAt u).same_lift }
  have hxR : x ∈ Rraw.domain :=
    (Rraw.mem_domain x).mpr fun u => ⟨(leftAt u).contains, (rightAt u).contains⟩
  let rAt : RepresentativeAt (dPiece T slot σ t.sign ⟨d, μ⟩ q) lift x :=
    ⟨Rraw, hxR, rfl⟩
  have hjet := dRawProductJet_eq Rraw word hxR
  have hterms : complexIndependentJet word
      ((liftedRawProduct (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ).value Rraw) x =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ,
        dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
          hq hqld idx.val.1 idx.val.2 word z := by
    refine hjet.trans (Finset.sum_congr rfl ?_)
    intro idx _
    by_cases hboth : UnderPrefix p π ⟨d, idx.val.1⟩ ∧ UnderPrefix q 0 ⟨d, idx.val.2⟩
    · have hU1 : UnderPrefix p π ⟨d, idx.val.1⟩ := hboth.1
      have hU2 : UnderPrefix q 0 ⟨d, idx.val.2⟩ := hboth.2
      have hmem : idx.val ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign d μ :=
        idx.property
      have hlabL := deriv_tail_fiber_label_mem T slot σ R ht hqmem (le_of_lt hqlt)
        idx.val hmem hU1
      have hlabS := deriv_symbol_fiber_label_mem T slot σ R ht hqlt idx.val hmem hU2
      have hzL : z ∈ (L i).domain t.sign ⟨d, idx.val.1⟩ :=
        tailCover.parent t.sign t.band idx.val.1 hlabL hz
      have hzS : z ∈ (Ls i q hq).domain t.sign ⟨d, idx.val.2⟩ :=
        (symbolsCover q hq).parent t.sign t.band idx.val.2 hlabS hz
      have htagW : ((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).tag
          (Rraw.left idx) = ((L i).raw t.sign ⟨d, idx.val.1⟩).lift := by
        have hLlift := (dTail_raw_lift (L i) t.sign d idx.val.1).trans
          (dLevelLift_castSucc (E i) t.sign t.band)
        exact (leftAt idx).same_lift.trans hLlift.symm
      have htagP : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
          ⟨d, idx.val.2⟩).tag (Rraw.right idx) =
          ((Ls i q hq).raw t.sign ⟨d, idx.val.2⟩).lift := by
        have hSlift := (dTail_raw_lift (Ls i q hq) t.sign d idx.val.2).trans
          (dLevelLift_castSucc (E i) t.sign t.band)
        exact (rightAt idx).same_lift.trans hSlift.symm
      have hxW : x ∈ ((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).domain
          (Rraw.left idx) := (leftAt idx).contains
      have hxP : x ∈ ((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
          ⟨d, idx.val.2⟩).domain (Rraw.right idx) := (rightAt idx).contains
      have hmap : (wordSplits word).map (fun s =>
            complexIndependentJet s.1
              (((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).value
                (Rraw.left idx)) x *
            complexIndependentJet s.2
              (((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
                ⟨d, idx.val.2⟩).value (Rraw.right idx)) x) =
          (wordSplits word).map (fun s =>
            (((idx.val.1 ⟨q.val, hqld⟩ : ℝ) : ℂ) *
                ((L i).raw t.sign ⟨d, idx.val.1⟩).jet s.1 z) *
              ((Ls i q hq).raw t.sign ⟨d, idx.val.2⟩).jet s.2 z) := by
        refine List.map_congr_left ?_
        intro s _
        rw [dWeightLive_jet T (L i) hqld hU1 hzL (Rraw.left idx) htagW s.1 hxW,
          dPrefixLive_jet T slot σ q hq (Ls i q hq) hU2 hzS (Rraw.right idx) htagP s.2 hxP]
      rw [hmap]
      exact (ite_eq_left hboth).symm
    · have hdead : (wordSplits word).map (fun s =>
          complexIndependentJet s.1
            (((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).value
              (Rraw.left idx)) x *
          complexIndependentJet s.2
            (((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
              ⟨d, idx.val.2⟩).value (Rraw.right idx)) x) =
          (wordSplits word).map (fun _ => (0 : ℂ)) := by
        refine List.map_congr_left ?_
        intro s _
        rcases not_and_or.mp hboth with hdeadL | hdeadR
        · have hnot : ¬ (q.val < (⟨d, idx.val.1⟩ : PacketLabel m).1.val ∧
              UnderPrefix p π ⟨d, idx.val.1⟩) := by
            intro h
            exact hdeadL h.2
          rw [dWeightDead_jet T hnot (Rraw.left idx) s.1 x, zero_mul]
        · rw [dPrefixDead_jet T slot σ hdeadR (Rraw.right idx) s.2 x, mul_zero]
      rw [hdead, dMap_sum_zero (wordSplits word) (fun _ => (0 : ℂ)) (fun _ _ => rfl)]
      exact (ite_eq_right hboth).symm
  refine ⟨rAt, ?_⟩
  unfold dBandJetAt
  rw [dite_eq_left hq, dite_eq_left hqld]
  simpa [dPiece, d, μ] using hterms

set_option maxHeartbeats 2000000 in
/-- The mixed sum over a list of bands below the output parent. -/
private theorem deriv_output_band_list_jet
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (qs : List (Fin m)) (hqs : ∀ q ∈ qs, p ≤ q ∧ q.val < t.band.val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ r : RepresentativeAt
        (qs.foldr (fun q acc =>
          liftedAdd (dPiece T slot σ t.sign ⟨t.band.castSucc, t.prefixValues⟩ q) acc)
          (liftedConstant Tag (n + k) 0))
        ((E i).lift t.sign t.band) ((A.test i).input z),
      complexIndependentJet word
        ((qs.foldr (fun q acc =>
          liftedAdd (dPiece T slot σ t.sign ⟨t.band.castSucc, t.prefixValues⟩ q) acc)
          (liftedConstant Tag (n + k) 0)).value r.representative)
        ((A.test i).input z) =
        (qs.map fun q => dBandJetAt T slot σ (L i) (fun q h => Ls i q h)
          t.sign t.band.castSucc t.prefixValues q word z).sum := by
  classical
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let x := (A.test i).input z
  let lift := (E i).lift t.sign t.band
  induction qs with
  | nil =>
      refine ⟨⟨lift, Set.mem_univ _, rfl⟩, ?_⟩
      simp only [List.foldr, List.map_nil, List.sum_nil]
      rw [dConstJet_eq]
      split_ifs <;> rfl
  | cons q qs ih =>
      have hq1 := hqs q List.mem_cons_self
      have htail : ∀ q' ∈ qs, p ≤ q' ∧ q'.val < t.band.val :=
        fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
      obtain ⟨rHead, hHead⟩ := deriv_output_band_product_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ L Ls ht hz
        hq1.1 hq1.2 word
      obtain ⟨rTail, hTail⟩ := ih htail
      let rAdd : AddRep (dPiece T slot σ t.sign label q)
          (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
            (liftedConstant Tag (n + k) 0)) := {
        lift := lift
        repF := rHead.representative
        repG := rTail.representative
        coherentF := rHead.same_lift
        coherentG := rTail.same_lift }
      have hsplit := dAddJet_eq rAdd word ⟨rHead.contains, rTail.contains⟩
      refine ⟨⟨rAdd, ⟨rHead.contains, rTail.contains⟩, rfl⟩, ?_⟩
      calc
        complexIndependentJet word
            ((liftedAdd (dPiece T slot σ t.sign label q)
              (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
                (liftedConstant Tag (n + k) 0))).value rAdd) x =
            complexIndependentJet word
              ((dPiece T slot σ t.sign label q).value rHead.representative) x +
            complexIndependentJet word
              ((qs.foldr (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
                (liftedConstant Tag (n + k) 0)).value rTail.representative) x := hsplit
        _ = dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
              t.prefixValues q word z +
            (qs.map fun q => dBandJetAt T slot σ (L i) (fun q h => Ls i q h)
              t.sign t.band.castSucc t.prefixValues q word z).sum := by
          rw [hHead, hTail]
        _ = ((q :: qs).map fun q => dBandJetAt T slot σ (L i) (fun q h => Ls i q h)
              t.sign t.band.castSucc t.prefixValues q word z).sum := by
          simp [List.map_cons, List.sum_cons]

set_option maxHeartbeats 2000000 in
/-- The witness parent value jet is the slot derivative of the tail raw plus the mixed
band products at the bands strictly below the output band. -/
private theorem deriv_output_parent_value_jet
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    complexIndependentJet word
      (((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value w.parent)
      ((A.test i).input z) =
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum := by
  classical
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let x := (A.test i).input z
  let lift := (E i).lift t.sign t.band
  have hparLabel : (t.sign, label) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels :=
    deriv_tail_parent_label_mem T slot σ R ht (u := ⟨t.sign, t.band, t.prefixValues,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
        t.sign t.band 0)⟩) List.mem_cons_self
  have hzdom : z ∈ (L i).domain t.sign label :=
    tailCover.parent t.sign t.band t.prefixValues hparLabel hz
  let rLevel := deriv_evaluation_level_representativeAt (L i) t.sign label.1 label.2 z hzdom
  let tailRep : RepresentativeAt (T.atlas.raw t.sign label) lift x :=
    ⟨rLevel.representative, rLevel.contains,
      rLevel.same_lift.trans (dLevelLift_castSucc (E i) t.sign t.band)⟩
  let rEval : RepresentativeAt (T.atlas.raw t.sign label)
      ((L i).raw t.sign label).lift x :=
    ⟨rLevel.representative, rLevel.contains,
      rLevel.same_lift.trans (dTail_raw_lift (L i) t.sign label.1 label.2).symm⟩
  have htailJet := evaluation_jet_at_representative ((L i).raw t.sign label) hzdom rEval
    (word ++ [slot])
  let rSlot : RepresentativeAt
      (liftedIndependentJet (T.atlas.raw t.sign label) [slot]) lift x :=
    ⟨rLevel.representative, rLevel.contains, tailRep.same_lift⟩
  have hslot : complexIndependentJet word
      ((liftedIndependentJet (T.atlas.raw t.sign label) [slot]).value rSlot.representative) x =
      ((L i).raw t.sign label).jet (word ++ [slot]) z := by
    have hfun : (liftedIndependentJet (T.atlas.raw t.sign label) [slot]).value
        rSlot.representative =
        complexIndependentJet [slot] ((T.atlas.raw t.sign label).value rLevel.representative) := by
      rfl
    rw [hfun]
    exact (congrFun (independentJet_append word [slot]
      ((T.atlas.raw t.sign label).value rLevel.representative)) x).trans htailJet.symm
  have hreachLabel : reachableRawPrefix T.atlas.tree t.sign
      (Nat.lt_succ_iff.mp label.1.isLt) label.2 := hreach
  have hslotTerm : derivSlotTerm T.atlas slot t.sign label =
      liftedIndependentJet (T.atlas.raw t.sign label) [slot] := by
    unfold derivSlotTerm
    rw [if_pos hreachLabel]
  have htransport {g : LiftedFunction Tag (n + k)}
      (heq : g = (derivAtlas T slot σ).raw t.sign label)
      (r : RepresentativeAt g lift x)
      (hjet : complexIndependentJet word (g.value r.representative) x =
        ((L i).raw t.sign label).jet (word ++ [slot]) z +
          ((dBandsAt (p := p) label).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
              q word z).sum) :
      complexIndependentJet word
        (((derivAtlas T slot σ).raw t.sign label).value w.parent) x =
        ((L i).raw t.sign label).jet (word ++ [slot]) z +
          ((dBandsAt (p := p) label).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
              q word z).sum := by
    let rAtlas := r.cast heq
    have hagree := representative_jet_eq ((derivAtlas T slot σ).raw t.sign label)
      ⟨w.parent, w.parent_domain w.input_mem, w.parent_tag⟩ rAtlas word
    exact hagree.trans ((dCast_jet heq r word).trans hjet)
  by_cases hle : label.1.val ≤ p.val
  · have heqRaw : liftedIndependentJet (T.atlas.raw t.sign label) [slot] =
        derivRaw T.atlas (symAtlas T.atlas σ) p π slot t.sign label := by
      simp [derivRaw, hle, hslotTerm]
    have heqAtlas : liftedIndependentJet (T.atlas.raw t.sign label) [slot] =
        (derivAtlas T slot σ).raw t.sign label :=
      heqRaw.trans ((derivAtlas_spec T slot σ).2.2.2 t.sign label).symm
    exact htransport heqAtlas rSlot (by
      rw [dBandsAt_empty hle]
      simp only [List.map_nil, List.sum_nil, add_zero]
      exact hslot)
  · have hqs : ∀ q ∈ dBandsAt (p := p) label, p ≤ q ∧ q.val < t.band.val := by
      intro q hq
      exact dMem_bandsAt hq
    obtain ⟨rMixed, hMixed⟩ := deriv_output_band_list_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ L Ls ht hz
      (dBandsAt (p := p) label) hqs word
    have hmixedEq : (dBandsAt (p := p) label).foldr
        (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
        (liftedConstant Tag (n + k) 0) =
        mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label := by
      dsimp [mixedRaw, dBandsAt, dPiece, label]
    let rMixed' := rMixed.cast hmixedEq
    let rAdd : AddRep (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) := {
      lift := lift
      repF := rSlot.representative
      repG := rMixed'.representative
      coherentF := rSlot.same_lift
      coherentG := rMixed'.same_lift }
    let rAddAt : RepresentativeAt
        (liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label)) lift x :=
      ⟨rAdd, ⟨rSlot.contains, rMixed'.contains⟩, rfl⟩
    have heqRaw : liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) =
        derivRaw T.atlas (symAtlas T.atlas σ) p π slot t.sign label := by
      simp [derivRaw, hle, hslotTerm]
    have heqAtlas : liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) =
        (derivAtlas T slot σ).raw t.sign label :=
      heqRaw.trans ((derivAtlas_spec T slot σ).2.2.2 t.sign label).symm
    have hsplit := dAddJet_eq rAdd word ⟨rSlot.contains, rMixed'.contains⟩
    have hmixedJet : complexIndependentJet word
        ((mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label).value rMixed'.representative)
        x = ((dBandsAt (p := p) label).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
            q word z).sum :=
      (dCast_jet hmixedEq rMixed word).trans hMixed
    exact htransport heqAtlas rAddAt (by
      calc
        complexIndependentJet word
            ((liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
              (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label)).value rAdd) x =
            complexIndependentJet word
              ((liftedIndependentJet (T.atlas.raw t.sign label) [slot]).value
                rSlot.representative) x +
            complexIndependentJet word
              ((mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label).value
                rMixed'.representative) x := hsplit
        _ = ((L i).raw t.sign label).jet (word ++ [slot]) z +
            ((dBandsAt (p := p) label).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
                q word z).sum := by
          rw [hslot, hmixedJet])

/-- The output remainder jet is the tail slot jet of the parent, plus the mixed band
products below the output band, minus the weighted child value jets. -/
private theorem deriv_output_remainder_parent_jet
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum -
      ∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            complexIndependentJet qp.2
              (((derivAtlas T slot σ).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
              ((A.test i).input z)).sum := by
  rw [deriv_output_remainder_split T slot σ L' τ hz w word,
    deriv_output_parent_value_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ L Ls L' τ ht hz w word hreach]

/-- The slot-extended jet of the tail parent expands by its transition at the budget
lowered by the output-band symbol. -/
private theorem deriv_tail_parent_slot_expansion
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z =
      tr.remainder i (word ++ [slot]) z +
        ∑ a : tr.truncation.terms,
          ((wordSplits (word ++ [slot])).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum := by
  let u : TransitionRequest m :=
    ⟨t.sign, t.band, t.prefixValues,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
        t.sign t.band 0)⟩
  refine deriv_transition_parent_expansion_gen (pointCover := tailCover) (bandStart := bandStart) (gateReady := tailReady) (T := A.test i) L tr ?_ ?_ (word ++ [slot]) hz
  · exact deriv_tail_parent_label_mem T slot σ R ht (u := u) List.mem_cons_self
  · intro a
    have hchild : a.val ∈ T.atlas.tree.children t.sign t.band t.prefixValues :=
      ((tr.truncation.exact_terms a.val).mp a.property).1
    have hcut : a.val < max 0 u.budget + 1 := tr.truncation_terms a.val a.property
    have hsource : a.val ∈ (sourcePrefixTruncation T.atlas.tree u.sign u.band
        u.prefixValues u.budget).terms :=
      ((sourcePrefixTruncation T.atlas.tree u.sign u.band u.prefixValues
        u.budget).exact_terms a.val).mpr ⟨hchild, hcut⟩
    simpa [tailRequested] using
      deriv_tail_request_childUse_mem T slot σ R
        (deriv_tail_parent_transition_mem T slot σ R ht) hsource

/-- Splitting the tail parent's Leibniz sum into the slot on the child factor and the
slot on the phase factor. -/
private theorem deriv_tail_parent_slot_split
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z =
      tr.remainder i (word ++ [slot]) z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).jet (qp.2 ++ [slot]) z).sum +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum := by
  rw [deriv_tail_parent_slot_expansion (tailCover := tailCover) (tailReady := tailReady) (bandStart := bandStart) T slot σ L t ht H K tr word hz]
  simp_rw [dSplitsSnoc_sum word slot]
  rw [Finset.sum_add_distrib, add_assoc]

/-- Appending one slot to a transition weight differentiates the phase: the weight is
`c` times the phase times the slot logarithmic derivative of the band logarithm. -/
private theorem deriv_phase_append_weight
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T₀.geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (htag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (s₀ : ComplexDerivativeSlot (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) :
    transitionWeightJet E sign j c (word ++ [s₀]) z =
      complexIndependentJet word (fun y =>
        (c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y)) *
          (-(Complex.exp ((C.logarithm sign j j).value rate y) *
            complexIndependentJet [s₀]
              ((C.logarithm sign j j).value rate) y))) (T₀.input z) := by
  rw [deriv_transitionWeightJet_eq_rateRepresentative sign j c z hz rate hrate htag
    (word ++ [s₀])]
  exact dPhaseJet_append ((C.logarithm sign j j).value rate)
    ((C.logarithm sign j j).domain rate)
    ((C.logarithm sign j j).domain_open rate)
    ((C.logarithm sign j j).smooth rate)
    c word s₀ (T₀.input z) hrate

/-- The Leibniz sum of a phase-slot coefficient against a second factor is the jet of
their product. The coefficient is `c` times the phase times the slot logarithmic
derivative. -/
private theorem deriv_phase_slot_leibniz {d : ℕ}
    (Λ f : ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (c : ℝ) (s₀ : ComplexDerivativeSlot d)
    (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) (hx : x ∈ U) :
    ((wordSplits word).map fun qp =>
      complexIndependentJet qp.1 (fun y =>
        (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
          (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))) x *
        complexIndependentJet qp.2 f x).sum =
      complexIndependentJet word (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
          (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))) * f y) x := by
  have hcexpΛ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (Λ y)) U := hΛ.cexp
  have hphase : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Λ y))) U :=
    (contDiffOn_const.mul hcexpΛ).cexp
  have hσ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => -(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y)) U :=
    (hcexpΛ.mul (smooth_jet_contDiffOn Λ U hU hΛ [s₀])).neg
  let coeff : ComplexSpace d → ℂ := fun y =>
    (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
      (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))
  have hcoeff : ContDiffOn ℝ (⊤ : ℕ∞) coeff U :=
    (contDiffOn_const.mul hphase).mul hσ
  exact (complexIndependentJet_mul_all_explicit word coeff f U hU
    (smooth_jets_differentiable coeff U hU hcoeff)
    (smooth_jets_differentiable f U hU hf) x hx).symm

/-- A lowered budget decays at least as fast as the output budget on a nonnegative scale. -/
private theorem deriv_lowBudget_decay_le (M L S K : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    K * Real.exp (-lowBudget M L * S) ≤ K * Real.exp (-M * S) := by
  have hbudget : M ≤ lowBudget M L := by
    unfold lowBudget
    have hmax : M ≤ max 0 M := le_max_right _ _
    have hmin : min 0 L ≤ 0 := min_le_left _ _
    linarith
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [hbudget, hS, mul_nonneg (sub_nonneg.mpr hbudget) hS]))
    hK

/-- A symbol raw agrees, on a neighbourhood of the input, with the owning logarithmic
derivative `-exp(Λ) · D_slot Λ` at the retained rate representative. -/
private theorem deriv_symbol_root_eventuallyEq
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m)
    (g : LiftedFunction Tag (n + k))
    (s₀ : ComplexDerivativeSlot (n + k))
    (hg : LocalPacketFormula C g (owningSymbolFormula C sign j s₀))
    (r : g.Representative) (htag : g.tag r = E.lift sign j)
    (z : ℂ) (hx : T₀.input z ∈ g.domain r)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (hrateTag : (C.logarithm sign j j).tag rate = E.lift sign j) :
    g.value r =ᶠ[𝓝 (T₀.input z)] fun y =>
      -(Complex.exp ((C.logarithm sign j j).value rate y) *
        complexIndependentJet [s₀] ((C.logarithm sign j j).value rate) y) := by
  classical
  let x := T₀.input z
  let Λ := (C.logarithm sign j j).value rate
  let σ0 : ComplexSpace (n + k) → ℂ := fun y =>
    -(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y)
  let fml := owningSymbolFormula C sign j s₀
  let logA := PacketAtom.logarithm (C := C) sign j j
  obtain ⟨Win, v, hW, hxW, _, hat, _, heq⟩ := hg.local_formula r x hx
  have hatom : logA ∈ fml.atoms := by
    simp [fml, logA, owningSymbolFormula, PacketFormula.atoms]
  obtain ⟨rlog, htaglog, hdomlog, heqlog⟩ := hat logA hatom
  have htaglog' : (C.logarithm sign j j).tag rlog = (C.logarithm sign j j).tag rate := by
    rw [show (C.logarithm sign j j).tag rlog = g.tag r from htaglog, htag, hrateTag]
  let U := Win ∩ (C.logarithm sign j j).domain rate ∩ (C.logarithm sign j j).domain rlog
  have hU : IsOpen U :=
    (hW.inter ((C.logarithm sign j j).domain_open rate)).inter
      ((C.logarithm sign j j).domain_open rlog)
  have hxU : x ∈ U := ⟨⟨hxW, hrate⟩, hdomlog hxW⟩
  have hlogEq : Set.EqOn (v logA) Λ U := by
    intro y hy
    rw [heqlog hy.1.1]
    exact (C.logarithm sign j j).overlap rlog rate htaglog' ⟨hy.2, hy.1.2⟩
  have hform : Set.EqOn (fml.eval v) σ0 U := by
    intro y hy
    have hv : v logA =ᶠ[𝓝 y] Λ :=
      Filter.eventually_of_mem (hU.mem_nhds hy) hlogEq
    have hexp : (fun t => Complex.exp (v logA t)) =ᶠ[𝓝 y] (fun t => Complex.exp (Λ t)) := by
      filter_upwards [hv] with t ht
      exact congrArg Complex.exp ht
    have hjetΛ : complexIndependentJet [s₀] (fun t => Complex.exp (v logA t)) y =
        complexIndependentJet [s₀] (fun t => Complex.exp (Λ t)) y :=
      (complexIndependentJet_eventuallyEq hexp [s₀]).self_of_nhds
    have hΛdiff : DifferentiableAt ℝ Λ y :=
      smooth_jets_differentiable Λ ((C.logarithm sign j j).domain rate)
        ((C.logarithm sign j j).domain_open rate)
        ((C.logarithm sign j j).smooth rate) [] y hy.1.2
    have hslot : complexIndependentJet [s₀] (fun t => Complex.exp (Λ t)) y =
        Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y :=
      dExpJet_slot Λ s₀ hΛdiff
    simp only [fml, owningSymbolFormula, PacketFormula.eval, logA]
    rw [hjetΛ, hslot]
    ring
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact (heq hy.1.1).trans (hform hy)

/-- A symbol raw, identified with the owning logarithmic derivative, has the same jets as
`-exp(Λ) · D_slot Λ` at the retained rate representative. -/
private theorem deriv_symbol_root_jet
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m)
    (g : LiftedFunction Tag (n + k))
    (s₀ : ComplexDerivativeSlot (n + k))
    (hg : LocalPacketFormula C g (owningSymbolFormula C sign j s₀))
    (r : g.Representative) (htag : g.tag r = E.lift sign j)
    (z : ℂ) (hx : T₀.input z ∈ g.domain r)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (hrateTag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (g.value r) (T₀.input z) =
      complexIndependentJet word (fun y =>
        -(Complex.exp ((C.logarithm sign j j).value rate y) *
          complexIndependentJet [s₀] ((C.logarithm sign j j).value rate) y))
        (T₀.input z) :=
  (complexIndependentJet_eventuallyEq
    (deriv_symbol_root_eventuallyEq sign j g s₀ hg r htag z hx rate hrate hrateTag)
    word).self_of_nhds

/-- A transition weight with one appended slot is the word-jet of `c` times the phase
times the symbol raw. -/
private theorem deriv_phase_symbol_weight
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T₀.geometry.room sign j).domain)
    (g : LiftedFunction Tag (n + k))
    (s₀ : ComplexDerivativeSlot (n + k))
    (hg : LocalPacketFormula C g (owningSymbolFormula C sign j s₀))
    (r : g.Representative) (htag : g.tag r = E.lift sign j)
    (hx : T₀.input z ∈ g.domain r)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (hrateTag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    transitionWeightJet E sign j c (word ++ [s₀]) z =
      complexIndependentJet word (fun y =>
        (c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y)) *
          (g.value r y)) (T₀.input z) := by
  rw [deriv_phase_append_weight sign j c z hz rate hrate hrateTag s₀ word]
  let x := T₀.input z
  let Λ := (C.logarithm sign j j).value rate
  have hnear :=
    (deriv_symbol_root_eventuallyEq sign j g s₀ hg r htag z hx rate hrate hrateTag).symm
  have hprod :
      (fun y => (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
        (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))) =ᶠ[𝓝 x]
      (fun y => (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
        (g.value r y)) := by
    filter_upwards [hnear] with y hy
    rw [hy]
  exact (complexIndependentJet_eventuallyEq hprod word).self_of_nhds

/-- The Leibniz sum of an appended transition weight against a smooth factor is the
word-jet of `c` times the phase times the symbol raw times that factor. -/
private theorem deriv_phase_symbol_child_jet
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T₀.geometry.room sign j).domain)
    (g : LiftedFunction Tag (n + k))
    (s₀ : ComplexDerivativeSlot (n + k))
    (hg : LocalPacketFormula C g (owningSymbolFormula C sign j s₀))
    (r : g.Representative) (htag : g.tag r = E.lift sign j)
    (hxg : T₀.input z ∈ g.domain r)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (hrateTag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (f : ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hxU : T₀.input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet E sign j c (qp.1 ++ [s₀]) z *
        complexIndependentJet qp.2 f (T₀.input z)).sum =
      complexIndependentJet word (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y)) *
          (g.value r y)) * f y) (T₀.input z) := by
  let x := T₀.input z
  let Λ := (C.logarithm sign j j).value rate
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U :=
    ((C.logarithm sign j j).smooth rate).mono hUrate
  have hweight :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E sign j c (qp.1 ++ [s₀]) z *
          complexIndependentJet qp.2 f x).sum =
      ((wordSplits word).map fun qp =>
        complexIndependentJet qp.1 (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
            (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))) x *
          complexIndependentJet qp.2 f x).sum := by
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro qp _
    refine congrArg (fun t => t * complexIndependentJet qp.2 f x) ?_
    exact deriv_phase_append_weight sign j c z hz rate hrate hrateTag s₀ qp.1
  rw [hweight, deriv_phase_slot_leibniz Λ f U hU hΛ hf c s₀ word x hxU]
  have hnear :=
    (deriv_symbol_root_eventuallyEq sign j g s₀ hg r htag z hxg rate hrate hrateTag).symm
  have hprod :
      (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
          (-(Complex.exp (Λ y) * complexIndependentJet [s₀] Λ y))) * f y) =ᶠ[𝓝 x]
      (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y)) *
          (g.value r y)) * f y) := by
    filter_upwards [hnear] with y hy
    rw [hy]
  exact (complexIndependentJet_eventuallyEq hprod word).self_of_nhds

/-- The owning root of a symbol atlas has a representative at the band lift on the room. -/
private noncomputable def deriv_symbol_root_representativeAt (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {q : Fin m} (hq : p ≤ q) (sign : Bool) {i : ι} {z : ℂ}
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room sign q).fringe) :
    RepresentativeAt ((σ q hq).atlas.raw sign ⟨q.castSucc, 0⟩)
      ((E i).lift sign q) ((A.test i).input z) := by
  classical
  have hroot : (sign, (⟨q.castSucc, (0 : Space q.val)⟩ : PacketLabel m)) ∈
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
    unfold requestedTailRequest
    refine Finset.mem_union_right _ ?_
    fin_cases sign <;> simp
  have hzdom : z ∈ (Ls i q hq).domain sign ⟨q.castSucc, 0⟩ :=
    (symbolsCover q hq).parent sign q 0 hroot hz
  let r := deriv_evaluation_level_representativeAt (Ls i q hq) sign q.castSucc
    (0 : Space q.val) z hzdom
  exact ⟨r.representative, r.contains,
    r.same_lift.trans (dLevelLift_castSucc (E i) sign q)⟩

/-- Jets of the symbol root agree with the jets of its tail evaluation. -/
private theorem deriv_symbol_root_eval_jet (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {q : Fin m} (hq : p ≤ q) (sign : Bool) {i : ι} {z : ℂ}
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room sign q).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
      (((σ q hq).atlas.raw sign ⟨q.castSucc, 0⟩).value
        (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hq sign hz).representative)
      ((A.test i).input z) =
      ((Ls i q hq).raw sign ⟨q.castSucc, 0⟩).jet word z := by
  classical
  have hroot : (sign, (⟨q.castSucc, (0 : Space q.val)⟩ : PacketLabel m)) ∈
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
    unfold requestedTailRequest
    refine Finset.mem_union_right _ ?_
    fin_cases sign <;> simp
  have hzdom : z ∈ (Ls i q hq).domain sign ⟨q.castSucc, 0⟩ :=
    (symbolsCover q hq).parent sign q 0 hroot hz
  let r0 := deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hq sign hz
  have htag : ((σ q hq).atlas.raw sign ⟨q.castSucc, 0⟩).tag r0.representative =
      ((Ls i q hq).raw sign ⟨q.castSucc, 0⟩).lift :=
    r0.same_lift.trans
      ((dLevelLift_castSucc (E i) sign q).symm.trans
        (dTail_raw_lift (Ls i q hq) sign q.castSucc (0 : Space q.val)).symm)
  exact (evaluation_jet_at_representative ((Ls i q hq).raw sign ⟨q.castSucc, 0⟩)
    hzdom ⟨r0.representative, r0.contains, htag⟩ word).symm

/-- A child omitted by the source truncation lies at or beyond the cutoff `max 0 M + 1`. -/
private theorem deriv_source_omitted_child_gap
    {T : PacketTree m n b} (sign : Bool) (j : Fin m) (α : Space j.val) (M a : ℝ)
    (hchild : a ∈ T.children sign j α)
    (hnot : a ∉ (sourcePrefixTruncation T sign j α M).terms) :
    max 0 M + 1 ≤ a := by
  have hiff := (sourcePrefixTruncation T sign j α M).exact_terms a
  have hcut : (sourcePrefixTruncation T sign j α M).cutoff = max 0 M + 1 := rfl
  have hbelow : ¬ a < (sourcePrefixTruncation T sign j α M).cutoff := by
    intro hlt
    exact hnot (hiff.mpr ⟨hchild, hlt⟩)
  rw [hcut] at hbelow
  exact le_of_not_gt hbelow

/-- The jet of a tail evaluation at a child label is the ambient jet of the atlas raw
at a representative selected on the parent's fringe. -/
private theorem deriv_eval_child_jet_eq
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {R : PacketRequest m n k b} {T₀ : PacketTest F n b R}
    {E : PacketEvaluation C T₀}
    (L : TailEvalOn S V E)
    (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ)
    (z : ℂ) (pointCover : DerivCoversAt L z)
    (hz : z ∈ (T₀.geometry.room sign j).fringe)
    (huse : (⟨sign, PacketLabel.child j α c, none, j, .fringe⟩ :
      PacketDomainUse m) ∈ S.domainUses)
    (rep : (V.raw sign (PacketLabel.child j α c)).Representative)
    (hcontains : T₀.input z ∈ (V.raw sign (PacketLabel.child j α c)).domain rep)
    (htag : (V.raw sign (PacketLabel.child j α c)).tag rep =
      (L.raw sign (PacketLabel.child j α c)).lift)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (L.raw sign (PacketLabel.child j α c)).jet word z =
      complexIndependentJet word
        ((V.raw sign (PacketLabel.child j α c)).value rep) (T₀.input z) := by
  classical
  let childLabel := PacketLabel.child j α c
  let udom : PacketDomainUse m := ⟨sign, childLabel, none, j, .fringe⟩
  have hguard : udom.owner.val + 1 = udom.label.1.val ∧ udom.region = .fringe := by
    constructor
    · simp [udom, childLabel, PacketLabel.child]
    · rfl
  have hdomChild : z ∈ L.domain sign childLabel :=
    (pointCover.use udom huse rfl (Or.inr (Or.inl hguard))) hz
  exact evaluation_jet_at_representative (L.raw sign childLabel) hdomChild
    ⟨rep, hcontains, htag⟩ word

/-- One phase-slot sum against a single tail child is the word-jet of the phase
times the symbol raw times that child. -/
private theorem deriv_left_slot_symbol_one
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {R : PacketRequest m n k b} {T₀ : PacketTest F n b R}
    {E : PacketEvaluation C T₀}
    (L : TailEvalOn S V E)
    (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ)
    (z : ℂ) (pointCover : DerivCoversAt L z)
    (hz : z ∈ (T₀.geometry.room sign j).fringe)
    (huse : (⟨sign, PacketLabel.child j α c, none, j, .fringe⟩ :
      PacketDomainUse m) ∈ S.domainUses)
    (child : (V.raw sign (PacketLabel.child j α c)).Representative)
    (hchild : T₀.input z ∈ (V.raw sign (PacketLabel.child j α c)).domain child)
    (hchildTag : (V.raw sign (PacketLabel.child j α c)).tag child =
      (L.raw sign (PacketLabel.child j α c)).lift)
    (g : LiftedFunction Tag (n + k))
    (s₀ : ComplexDerivativeSlot (n + k))
    (hg : LocalPacketFormula C g (owningSymbolFormula C sign j s₀))
    (r : g.Representative) (htag : g.tag r = E.lift sign j)
    (hxg : T₀.input z ∈ g.domain r)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (hrateTag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hUchild : U ⊆ (V.raw sign (PacketLabel.child j α c)).domain child)
    (hxU : T₀.input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet E sign j c (qp.1 ++ [s₀]) z *
        (L.raw sign (PacketLabel.child j α c)).jet qp.2 z).sum =
      complexIndependentJet word (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y)) *
          (g.value r y)) *
          ((V.raw sign (PacketLabel.child j α c)).value child y))
        (T₀.input z) := by
  classical
  let childLabel := PacketLabel.child j α c
  let f := (V.raw sign childLabel).value child
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    ((V.raw sign childLabel).smooth child).mono hUchild
  have hjets :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E sign j c (qp.1 ++ [s₀]) z *
          (L.raw sign childLabel).jet qp.2 z).sum =
      ((wordSplits word).map fun qp =>
        transitionWeightJet E sign j c (qp.1 ++ [s₀]) z *
          complexIndependentJet qp.2 f (T₀.input z)).sum := by
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro qp _
    refine congrArg (fun t => transitionWeightJet E sign j c (qp.1 ++ [s₀]) z * t) ?_
    exact deriv_eval_child_jet_eq (pointCover := pointCover) L sign j α c z hz huse child hchild hchildTag qp.2
  rw [hjets]
  exact deriv_phase_symbol_child_jet sign j c z hz.1 g s₀ hg r htag hxg
    rate hrate hrateTag f U hU hf hxU hUrate word

set_option maxHeartbeats 2000000 in
/-- One mixed band of a retained derivative child is the Leibniz sum of the tail and
symbol jets on that band. The output band itself is included. -/
private theorem deriv_output_child_band_jet
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    {q : Fin m} (hq : p ≤ q)
    (hql : q.val < (PacketLabel.child t.band t.prefixValues a).1.val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ r : RepresentativeAt
        (dPiece T slot σ t.sign (PacketLabel.child t.band t.prefixValues a) q)
        (deriv_childLift (E i) t.sign t.band) ((A.test i).input z),
      complexIndependentJet word
        ((dPiece T slot σ t.sign (PacketLabel.child t.band t.prefixValues a) q).value
          r.representative) ((A.test i).input z) =
        dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
          (PacketLabel.child t.band t.prefixValues a).1
          (PacketLabel.child t.band t.prefixValues a).2 q word z := by
  classical
  let childLabel : PacketLabel m := PacketLabel.child t.band t.prefixValues a
  let d : Fin (m + 1) := childLabel.1
  let μ : Space d.val := childLabel.2
  let x := (A.test i).input z
  let lift := deriv_childLift (E i) t.sign t.band
  have ha' : a < max 0 t.budget + 1 :=
    ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues
      t.budget).exact_terms a).mp ha |>.2
  have hlift : dLevelLift (E i) t.sign (nextLevel t.band) = lift := by
    show dLevelLift (E i) t.sign (nextLevel t.band) =
      deriv_childLift (E i) t.sign t.band
    unfold dLevelLift deriv_childLift
    have hval : ((nextLevel t.band : Fin (m + 1)) : ℕ) = t.band.val + 1 := rfl
    rw [hval]
  have hqmem : q ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  have hlevel : (PacketLabel.child t.band t.prefixValues a).1.val = t.band.val + 1 := by
    simp [PacketLabel.child]
  have hqle : q ≤ t.band := by
    have hql' : q.val < t.band.val + 1 := by simpa [hlevel] using hql
    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hql')
  have hsyme : (σ q hq).atlas = symAtlas T.atlas σ q := by
    simp [symAtlas, hq]
  let leftAt : ∀ u : RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ,
      RepresentativeAt ((weightFamily T.atlas p π q).raw t.sign ⟨d, u.val.1⟩) lift x :=
    fun u => deriv_weightFamily_representativeAt_of T.atlas p π q t.sign ⟨d, u.val.1⟩
      lift x fun h =>
        let split := deriv_child_fiber_split (t := t) (a := a) (q := q) (u := u)
        let hpref : UnderPrefix p π ⟨t.band.castSucc, Fin.init u.val.1⟩ :=
          ⟨Fin.le_def.mp hp, fun l => h.2.2 l⟩
        let hpr'' : (Fin.init u.val.1, Fin.init u.val.2) ∈ mixedFiber T.atlas
            (symAtlas T.atlas σ) p π q t.sign t.band.castSucc t.prefixValues := by
          simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset, weightFamily,
            prefixFamily] using split.1
        let huse := deriv_child_fiber_tail_use_mem T slot σ R ht hqmem hqle ha'
          (Fin.init u.val.1, Fin.init u.val.2) hpr'' hpref split.2.1 split.2.2.1
          split.2.2.2.symm
        let hzdom := deriv_eval_level_domain (pointCover := tailCover) (L i) (d := nextLevel t.band)
          (μ := Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last t.band.val)))
          (band := t.band) (by simp [nextLevel]) huse hz
        let r := deriv_evaluation_level_representativeAt (L i) t.sign (nextLevel t.band)
          (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last t.band.val))) z hzdom
        let hlabEq : (⟨nextLevel t.band, Fin.snoc (Fin.init u.val.1)
            (u.val.1 (Fin.last t.band.val))⟩ : PacketLabel m) = ⟨d, u.val.1⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self u.val.1))
        RepresentativeAt.cast
          (congrArg (fun lab : PacketLabel m => T.atlas.raw t.sign lab) hlabEq)
          ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
  let rightAt : ∀ u : RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ,
      RepresentativeAt
        ((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign ⟨d, u.val.2⟩) lift x :=
    fun u => deriv_prefixFamily_representativeAt_of (symAtlas T.atlas σ q) q t.sign
      ⟨d, u.val.2⟩ lift x fun h =>
        let split := deriv_child_fiber_split (t := t) (a := a) (q := q) (u := u)
        let rSym : RepresentativeAt ((σ q hq).atlas.raw t.sign ⟨d, u.val.2⟩) lift x := by
          by_cases hqj : q < t.band
          · let hsym : UnderPrefix q 0 ⟨t.band.castSucc, Fin.init u.val.2⟩ :=
              ⟨Fin.le_def.mp (le_of_lt hqj), fun l => h.2 l⟩
            let hpr'' : (Fin.init u.val.1, Fin.init u.val.2) ∈ mixedFiber T.atlas
                (symAtlas T.atlas σ) p π q t.sign t.band.castSucc t.prefixValues := by
              simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset, weightFamily,
                prefixFamily] using split.1
            let huse := deriv_child_fiber_symbol_use_mem T slot σ R ht hqj ha'
              (Fin.init u.val.1, Fin.init u.val.2) hpr'' hsym split.2.1 split.2.2.1
              split.2.2.2.symm
            let hzdom := deriv_eval_level_domain (pointCover := (symbolsCover q hq)) (Ls i q hq) (d := nextLevel t.band)
              (μ := Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last t.band.val)))
              (band := t.band) (by simp [nextLevel]) huse hz
            let r := deriv_evaluation_level_representativeAt (Ls i q hq) t.sign
              (nextLevel t.band)
              (Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last t.band.val))) z hzdom
            let hlabEq : (⟨nextLevel t.band, Fin.snoc (Fin.init u.val.2)
                (u.val.2 (Fin.last t.band.val))⟩ : PacketLabel m) = ⟨d, u.val.2⟩ :=
              Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self u.val.2))
            exact RepresentativeAt.cast
              (congrArg (fun lab : PacketLabel m => (σ q hq).atlas.raw t.sign lab) hlabEq)
              ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
          · have hqz : q = t.band := le_antisymm hqle (le_of_not_gt hqj)
            subst hqz
            let hinit2 : Fin.init u.val.2 = 0 := by
              funext l
              exact h.2 l
            have hsum : Fin.init u.val.1 + Fin.init u.val.2 = t.prefixValues := by
              simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset,
                rawPrefixProductFiber] using split.1.2.2
            have hpr1 : Fin.init u.val.1 = t.prefixValues := by
              rw [hinit2, add_zero] at hsum
              exact hsum
            let huse0 := deriv_child_fiber_symbol_use_mem_self T slot σ R ht ha'
              (Fin.init u.val.1, Fin.init u.val.2) hpr1 hinit2 split.2.1 split.2.2.1
              split.2.2.2.symm
            let huse : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc (0 : Space t.band.val)
                (u.val.2 (Fin.last t.band.val))⟩ : PacketLabel m), none, t.band, .fringe⟩ :
                PacketDomainUse m) ∈
                (requestedTailRequest t.band
                  (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).domainUses := by
              simpa [hinit2] using huse0
            let hzdom := deriv_eval_level_domain (pointCover := (symbolsCover t.band hq)) (Ls i t.band hq) (d := nextLevel t.band)
              (μ := Fin.snoc 0 (u.val.2 (Fin.last t.band.val)))
              (band := t.band) (by simp [nextLevel]) huse hz
            let r := deriv_evaluation_level_representativeAt (Ls i t.band hq) t.sign
              (nextLevel t.band) (Fin.snoc 0 (u.val.2 (Fin.last t.band.val))) z hzdom
            let hsn : Fin.snoc (0 : Space t.band.val) (u.val.2 (Fin.last t.band.val)) =
                u.val.2 := by
              rw [← hinit2]
              exact Fin.snoc_init_self u.val.2
            let hlabEq : (⟨nextLevel t.band, Fin.snoc 0 (u.val.2 (Fin.last t.band.val))⟩ :
                PacketLabel m) = ⟨d, u.val.2⟩ :=
              Sigma.ext rfl (heq_of_eq hsn)
            exact RepresentativeAt.cast
              (congrArg (fun lab : PacketLabel m => (σ t.band hq).atlas.raw t.sign lab) hlabEq)
              ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
        RepresentativeAt.cast
          (congrArg (fun V => V.raw t.sign ⟨d, u.val.2⟩) hsyme) rSym
  let Rraw : RawProductRepresentative (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ := {
    lift := lift
    left := fun u => (leftAt u).representative
    right := fun u => (rightAt u).representative
    left_lift := fun u => (leftAt u).same_lift
    right_lift := fun u => (rightAt u).same_lift }
  have hxR : x ∈ Rraw.domain :=
    (Rraw.mem_domain x).mpr fun u => ⟨(leftAt u).contains, (rightAt u).contains⟩
  let rAt : RepresentativeAt (dPiece T slot σ t.sign childLabel q) lift x :=
    ⟨Rraw, hxR, rfl⟩
  have hjet := dRawProductJet_eq Rraw word hxR
  have hterms : complexIndependentJet word
      ((liftedRawProduct (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ).value Rraw) x =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign d μ,
        dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
          hq hql idx.val.1 idx.val.2 word z := by
    refine hjet.trans (Finset.sum_congr rfl ?_)
    intro idx _
    by_cases hboth : UnderPrefix p π ⟨d, idx.val.1⟩ ∧ UnderPrefix q 0 ⟨d, idx.val.2⟩
    · have hU1 : UnderPrefix p π ⟨d, idx.val.1⟩ := hboth.1
      have hU2 : UnderPrefix q 0 ⟨d, idx.val.2⟩ := hboth.2
      obtain ⟨hpr', hb, hc, hbc⟩ :=
        deriv_child_fiber_split (t := t) (a := a) (q := q) (u := idx)
      have hpref : UnderPrefix p π ⟨t.band.castSucc, Fin.init idx.val.1⟩ :=
        ⟨Fin.le_def.mp hp, fun l => hU1.2 l⟩
      have hpr'' : (Fin.init idx.val.1, Fin.init idx.val.2) ∈ mixedFiber T.atlas
          (symAtlas T.atlas σ) p π q t.sign t.band.castSucc t.prefixValues := by
        simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset, weightFamily,
          prefixFamily] using hpr'
      have huseL := deriv_child_fiber_tail_use_mem T slot σ R ht hqmem hqle ha'
        (Fin.init idx.val.1, Fin.init idx.val.2) hpr'' hpref hb hc hbc.symm
      have hzdomL := deriv_eval_level_domain (pointCover := tailCover) (L i) (d := nextLevel t.band)
        (μ := Fin.snoc (Fin.init idx.val.1) (idx.val.1 (Fin.last t.band.val)))
        (band := t.band) (by simp [nextLevel]) huseL hz
      have hlabL : (⟨nextLevel t.band, Fin.snoc (Fin.init idx.val.1)
          (idx.val.1 (Fin.last t.band.val))⟩ : PacketLabel m) = ⟨d, idx.val.1⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self idx.val.1))
      have hzL : z ∈ (L i).domain t.sign ⟨d, idx.val.1⟩ := by
        simpa [hlabL] using hzdomL
      have htagW : ((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).tag
          (Rraw.left idx) = ((L i).raw t.sign ⟨d, idx.val.1⟩).lift := by
        have hLlift : ((L i).raw t.sign ⟨d, idx.val.1⟩).lift = lift := by
          rw [← hlabL]
          exact deriv_tailEvalOn_child_lift (L i) t.sign t.band (Fin.init idx.val.1)
            (idx.val.1 (Fin.last t.band.val))
        exact (leftAt idx).same_lift.trans hLlift.symm
      have hzS : z ∈ (Ls i q hq).domain t.sign ⟨d, idx.val.2⟩ := by
        by_cases hqj : q < t.band
        · have hsym : UnderPrefix q 0 ⟨t.band.castSucc, Fin.init idx.val.2⟩ :=
            ⟨Fin.le_def.mp (le_of_lt hqj), fun l => hU2.2 l⟩
          have huseS := deriv_child_fiber_symbol_use_mem T slot σ R ht hqj ha'
            (Fin.init idx.val.1, Fin.init idx.val.2) hpr'' hsym hb hc hbc.symm
          have hzdomS := deriv_eval_level_domain (pointCover := (symbolsCover q hq)) (Ls i q hq) (d := nextLevel t.band)
            (μ := Fin.snoc (Fin.init idx.val.2) (idx.val.2 (Fin.last t.band.val)))
            (band := t.band) (by simp [nextLevel]) huseS hz
          have hlabS : (⟨nextLevel t.band, Fin.snoc (Fin.init idx.val.2)
              (idx.val.2 (Fin.last t.band.val))⟩ : PacketLabel m) = ⟨d, idx.val.2⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self idx.val.2))
          simpa [hlabS] using hzdomS
        · have hqz : q = t.band := le_antisymm hqle (le_of_not_gt hqj)
          subst hqz
          have hinit2 : Fin.init idx.val.2 = 0 := by
            funext l
            exact hU2.2 l
          have hsum : Fin.init idx.val.1 + Fin.init idx.val.2 = t.prefixValues := by
            simpa [mixedFiber, rawProductFiberFinset, Set.Finite.mem_toFinset,
              rawPrefixProductFiber] using hpr'.2.2
          have hpr1 : Fin.init idx.val.1 = t.prefixValues := by
            rw [hinit2, add_zero] at hsum
            exact hsum
          have huse0 := deriv_child_fiber_symbol_use_mem_self T slot σ R ht ha'
            (Fin.init idx.val.1, Fin.init idx.val.2) hpr1 hinit2 hb hc hbc.symm
          have huseS : (⟨t.sign, (⟨nextLevel t.band, Fin.snoc (0 : Space t.band.val)
              (idx.val.2 (Fin.last t.band.val))⟩ : PacketLabel m), none, t.band, .fringe⟩ :
              PacketDomainUse m) ∈
              (requestedTailRequest t.band
                (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).domainUses := by
            simpa [hinit2] using huse0
          have hzdomS := deriv_eval_level_domain (pointCover := (symbolsCover t.band hq)) (Ls i t.band hq) (d := nextLevel t.band)
            (μ := Fin.snoc 0 (idx.val.2 (Fin.last t.band.val)))
            (band := t.band) (by simp [nextLevel]) huseS hz
          have hsn : Fin.snoc (0 : Space t.band.val) (idx.val.2 (Fin.last t.band.val)) =
              idx.val.2 := by
            rw [← hinit2]
            exact Fin.snoc_init_self idx.val.2
          have hlabS : (⟨nextLevel t.band, Fin.snoc 0 (idx.val.2 (Fin.last t.band.val))⟩ :
              PacketLabel m) = ⟨d, idx.val.2⟩ :=
            Sigma.ext rfl (heq_of_eq hsn)
          simpa [hlabS] using hzdomS
      have htagP : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign ⟨d, idx.val.2⟩).tag
          (Rraw.right idx) = ((Ls i q hq).raw t.sign ⟨d, idx.val.2⟩).lift := by
        have hSlift : ((Ls i q hq).raw t.sign ⟨d, idx.val.2⟩).lift = lift := by
          by_cases hqj : q < t.band
          · have hlabS : (⟨nextLevel t.band, Fin.snoc (Fin.init idx.val.2)
                (idx.val.2 (Fin.last t.band.val))⟩ : PacketLabel m) = ⟨d, idx.val.2⟩ :=
              Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self idx.val.2))
            rw [← hlabS]
            exact deriv_tailEvalOn_child_lift (Ls i q hq) t.sign t.band
              (Fin.init idx.val.2) (idx.val.2 (Fin.last t.band.val))
          · have hqz : q = t.band := le_antisymm hqle (le_of_not_gt hqj)
            subst hqz
            have hinit2 : Fin.init idx.val.2 = 0 := by
              funext l
              exact hU2.2 l
            have hsn : Fin.snoc (0 : Space t.band.val) (idx.val.2 (Fin.last t.band.val)) =
                idx.val.2 := by
              rw [← hinit2]
              exact Fin.snoc_init_self idx.val.2
            have hlabS : (⟨nextLevel t.band, Fin.snoc 0 (idx.val.2 (Fin.last t.band.val))⟩ :
                PacketLabel m) = ⟨d, idx.val.2⟩ :=
              Sigma.ext rfl (heq_of_eq hsn)
            rw [← hlabS]
            exact deriv_tailEvalOn_child_lift (Ls i t.band hq) t.sign t.band 0
              (idx.val.2 (Fin.last t.band.val))
        exact (rightAt idx).same_lift.trans hSlift.symm
      have hxW : x ∈ ((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).domain
          (Rraw.left idx) := (leftAt idx).contains
      have hxP : x ∈ ((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
          ⟨d, idx.val.2⟩).domain (Rraw.right idx) := (rightAt idx).contains
      have hmap : (wordSplits word).map (fun s =>
            complexIndependentJet s.1
              (((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).value
                (Rraw.left idx)) x *
            complexIndependentJet s.2
              (((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
                ⟨d, idx.val.2⟩).value (Rraw.right idx)) x) =
          (wordSplits word).map (fun s =>
            (((idx.val.1 ⟨q.val, hql⟩ : ℝ) : ℂ) *
                ((L i).raw t.sign ⟨d, idx.val.1⟩).jet s.1 z) *
              ((Ls i q hq).raw t.sign ⟨d, idx.val.2⟩).jet s.2 z) := by
        refine List.map_congr_left ?_
        intro s _
        rw [dWeightLive_jet T (L i) hql hU1 hzL (Rraw.left idx) htagW s.1 hxW,
          dPrefixLive_jet T slot σ q hq (Ls i q hq) hU2 hzS (Rraw.right idx) htagP s.2 hxP]
      rw [hmap]
      exact (ite_eq_left hboth).symm
    · have hdead : (wordSplits word).map (fun s =>
          complexIndependentJet s.1
            (((weightFamily T.atlas p π q).raw t.sign ⟨d, idx.val.1⟩).value
              (Rraw.left idx)) x *
          complexIndependentJet s.2
            (((prefixFamily (symAtlas T.atlas σ q) q 0).raw t.sign
              ⟨d, idx.val.2⟩).value (Rraw.right idx)) x) =
          (wordSplits word).map (fun _ => (0 : ℂ)) := by
        refine List.map_congr_left ?_
        intro s _
        rcases not_and_or.mp hboth with hdeadL | hdeadR
        · have hnot : ¬ (q.val < (⟨d, idx.val.1⟩ : PacketLabel m).1.val ∧
              UnderPrefix p π ⟨d, idx.val.1⟩) := by
            intro h
            exact hdeadL h.2
          rw [dWeightDead_jet T hnot (Rraw.left idx) s.1 x, zero_mul]
        · rw [dPrefixDead_jet T slot σ hdeadR (Rraw.right idx) s.2 x, mul_zero]
      rw [hdead, dMap_sum_zero (wordSplits word) (fun _ => (0 : ℂ)) (fun _ _ => rfl)]
      exact (ite_eq_right hboth).symm
  refine ⟨rAt, ?_⟩
  unfold dBandJetAt
  rw [dite_eq_left hq, dite_eq_left hql]
  simpa [dPiece, childLabel, d, μ] using hterms

set_option maxHeartbeats 2000000 in
/-- The mixed sum over a list of bands of one retained derivative child. -/
private theorem deriv_output_child_band_list_jet
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (qs : List (Fin m))
    (hqs : ∀ q ∈ qs, p ≤ q ∧ q.val < (PacketLabel.child t.band t.prefixValues a).1.val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ r : RepresentativeAt
        (qs.foldr (fun q acc =>
          liftedAdd (dPiece T slot σ t.sign (PacketLabel.child t.band t.prefixValues a) q) acc)
          (liftedConstant Tag (n + k) 0))
        (deriv_childLift (E i) t.sign t.band) ((A.test i).input z),
      complexIndependentJet word
        ((qs.foldr (fun q acc =>
          liftedAdd (dPiece T slot σ t.sign (PacketLabel.child t.band t.prefixValues a) q) acc)
          (liftedConstant Tag (n + k) 0)).value r.representative)
        ((A.test i).input z) =
        (qs.map fun q => dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
          (PacketLabel.child t.band t.prefixValues a).1
          (PacketLabel.child t.band t.prefixValues a).2 q word z).sum := by
  classical
  let label : PacketLabel m := PacketLabel.child t.band t.prefixValues a
  let x := (A.test i).input z
  let lift := deriv_childLift (E i) t.sign t.band
  induction qs with
  | nil =>
      refine ⟨⟨lift, Set.mem_univ _, rfl⟩, ?_⟩
      simp only [List.foldr, List.map_nil, List.sum_nil]
      rw [dConstJet_eq]
      split_ifs <;> rfl
  | cons q qs ih =>
      have hq1 := hqs q List.mem_cons_self
      have htail : ∀ q' ∈ qs, p ≤ q' ∧ q'.val < label.1.val :=
        fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
      obtain ⟨rHead, hHead⟩ := deriv_output_child_band_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp ha hz
        hq1.1 hq1.2 word
      obtain ⟨rTail, hTail⟩ := ih htail
      let rAdd : AddRep (dPiece T slot σ t.sign label q)
          (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
            (liftedConstant Tag (n + k) 0)) := {
        lift := lift
        repF := rHead.representative
        repG := rTail.representative
        coherentF := rHead.same_lift
        coherentG := rTail.same_lift }
      have hsplit := dAddJet_eq rAdd word ⟨rHead.contains, rTail.contains⟩
      refine ⟨⟨rAdd, ⟨rHead.contains, rTail.contains⟩, rfl⟩, ?_⟩
      calc
        complexIndependentJet word
            ((liftedAdd (dPiece T slot σ t.sign label q)
              (qs.foldr (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
                (liftedConstant Tag (n + k) 0))).value rAdd) x =
            complexIndependentJet word
              ((dPiece T slot σ t.sign label q).value rHead.representative) x +
            complexIndependentJet word
              ((qs.foldr (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
                (liftedConstant Tag (n + k) 0)).value rTail.representative) x := hsplit
        _ = dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2 q word z +
            (qs.map fun q => dBandJetAt T slot σ (L i) (fun q h => Ls i q h)
              t.sign label.1 label.2 q word z).sum := by
          rw [hHead, hTail]
        _ = ((q :: qs).map fun q => dBandJetAt T slot σ (L i) (fun q h => Ls i q h)
              t.sign label.1 label.2 q word z).sum := by
          simp [List.map_cons, List.sum_cons]

set_option maxHeartbeats 2000000 in
/-- The value jet of a retained derivative child is the slot jet of the tail raw at that
child, plus the mixed band products at every band up to and including the output band. -/
private theorem deriv_output_child_value_jet
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (a : τ.terms) (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    complexIndependentJet word
      (((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
      ((A.test i).input z) =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet
        (word ++ [slot]) z +
        ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
            (PacketLabel.child t.band t.prefixValues a.val).1
            (PacketLabel.child t.band t.prefixValues a.val).2 q word z).sum := by
  classical
  let label : PacketLabel m := PacketLabel.child t.band t.prefixValues a.val
  let x := (A.test i).input z
  let lift := deriv_childLift (E i) t.sign t.band
  have ha : a.val ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms := by
    simpa [hτ] using a.property
  have huse := deriv_output_childUse_mem T slot σ R ht ha
  have hzdom : z ∈ (L i).domain t.sign label :=
    deriv_eval_child_domain (pointCover := tailCover) (L i) t.sign t.band t.prefixValues a.val z huse hz
  let rChild := deriv_evaluation_child_representativeAt (L i) t.sign t.band
    t.prefixValues a.val z hzdom
  have htagEval : (T.atlas.raw t.sign label).tag rChild.representative =
      ((L i).raw t.sign label).lift :=
    rChild.same_lift.trans
      (deriv_tailEvalOn_child_lift (L i) t.sign t.band t.prefixValues a.val).symm
  let rEval : RepresentativeAt (T.atlas.raw t.sign label)
      ((L i).raw t.sign label).lift x :=
    ⟨rChild.representative, rChild.contains, htagEval⟩
  have htailJet := evaluation_jet_at_representative ((L i).raw t.sign label) hzdom rEval
    (word ++ [slot])
  let rSlot : RepresentativeAt
      (liftedIndependentJet (T.atlas.raw t.sign label) [slot]) lift x :=
    ⟨rChild.representative, rChild.contains, rChild.same_lift⟩
  have hslot : complexIndependentJet word
      ((liftedIndependentJet (T.atlas.raw t.sign label) [slot]).value rSlot.representative) x =
      ((L i).raw t.sign label).jet (word ++ [slot]) z := by
    have hfun : (liftedIndependentJet (T.atlas.raw t.sign label) [slot]).value
        rSlot.representative =
        complexIndependentJet [slot] ((T.atlas.raw t.sign label).value rChild.representative) := by
      rfl
    rw [hfun]
    exact (congrFun (independentJet_append word [slot]
      ((T.atlas.raw t.sign label).value rChild.representative)) x).trans htailJet.symm
  have hchildTag : ((derivAtlas T slot σ).raw t.sign label).tag (w.child a) = lift := by
    show ((derivAtlas T slot σ).raw t.sign label).tag (w.child a) =
      deriv_childLift (E i) t.sign t.band
    rw [(w.child_data a).2]
    exact deriv_tailEvalOn_child_lift (L' i) t.sign t.band t.prefixValues a.val
  have htransport {g : LiftedFunction Tag (n + k)}
      (heq : g = (derivAtlas T slot σ).raw t.sign label)
      (r : RepresentativeAt g lift x)
      (hjet : complexIndependentJet word (g.value r.representative) x =
        ((L i).raw t.sign label).jet (word ++ [slot]) z +
          ((dBandsAt (p := p) label).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
              q word z).sum) :
      complexIndependentJet word
        (((derivAtlas T slot σ).raw t.sign label).value (w.child a)) x =
        ((L i).raw t.sign label).jet (word ++ [slot]) z +
          ((dBandsAt (p := p) label).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
              q word z).sum := by
    let rAtlas := r.cast heq
    have hagree := representative_jet_eq ((derivAtlas T slot σ).raw t.sign label)
      ⟨w.child a, (w.child_data a).1 w.input_mem, hchildTag⟩ rAtlas word
    exact hagree.trans ((dCast_jet heq r word).trans hjet)
  by_cases hT : a.val ∈ T.atlas.tree.children t.sign t.band t.prefixValues
  · -- The child is a branch of the input tail tree, so it is reachable under the reachable parent.
    have hreachChild : reachableRawPrefix T.atlas.tree t.sign
        (Nat.lt_succ_iff.mp label.1.isLt) label.2 :=
      (deriv_reachableRawPrefix_snoc_iff_local T.atlas.tree t.sign t.band t.prefixValues a.val
        (Nat.succ_le_of_lt t.band.isLt)).mpr ⟨hreach, hT⟩
    have hslotEq : derivSlotTerm T.atlas slot t.sign label =
        liftedIndependentJet (T.atlas.raw t.sign label) [slot] := by
      unfold derivSlotTerm
      rw [if_pos hreachChild]
    by_cases hle : label.1.val ≤ p.val
    · have heqRaw : liftedIndependentJet (T.atlas.raw t.sign label) [slot] =
          derivRaw T.atlas (symAtlas T.atlas σ) p π slot t.sign label := by
        unfold derivRaw
        rw [if_pos hle, hslotEq]
      have heqAtlas : liftedIndependentJet (T.atlas.raw t.sign label) [slot] =
          (derivAtlas T slot σ).raw t.sign label :=
        heqRaw.trans ((derivAtlas_spec T slot σ).2.2.2 t.sign label).symm
      exact htransport heqAtlas rSlot (by
        rw [dBandsAt_empty hle]
        simp only [List.map_nil, List.sum_nil, add_zero]
        exact hslot)
    · have hqs : ∀ q ∈ dBandsAt (p := p) label, p ≤ q ∧ q.val < label.1.val := by
        intro q hq
        exact dMem_bandsAt hq
      obtain ⟨rMixed, hMixed⟩ := deriv_output_child_band_list_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp ha hz
        (dBandsAt (p := p) label) hqs word
      have hmixedEq : (dBandsAt (p := p) label).foldr
          (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
          (liftedConstant Tag (n + k) 0) =
          mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label := by
        dsimp [mixedRaw, dBandsAt, dPiece, label]
      let rMixed' := rMixed.cast hmixedEq
      let rAdd : AddRep (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) := {
        lift := lift
        repF := rSlot.representative
        repG := rMixed'.representative
        coherentF := rSlot.same_lift
        coherentG := rMixed'.same_lift }
      let rAddAt : RepresentativeAt
          (liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label)) lift x :=
        ⟨rAdd, ⟨rSlot.contains, rMixed'.contains⟩, rfl⟩
      have heqRaw : liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) =
          derivRaw T.atlas (symAtlas T.atlas σ) p π slot t.sign label := by
        unfold derivRaw
        rw [if_neg hle, hslotEq]
      have heqAtlas : liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) =
          (derivAtlas T slot σ).raw t.sign label :=
        heqRaw.trans ((derivAtlas_spec T slot σ).2.2.2 t.sign label).symm
      have hsplit := dAddJet_eq rAdd word ⟨rSlot.contains, rMixed'.contains⟩
      have hmixedJet : complexIndependentJet word
          ((mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label).value
            rMixed'.representative) x = ((dBandsAt (p := p) label).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
            q word z).sum :=
        (dCast_jet hmixedEq rMixed word).trans hMixed
      exact htransport heqAtlas rAddAt (by
        calc
          complexIndependentJet word
              ((liftedAdd (liftedIndependentJet (T.atlas.raw t.sign label) [slot])
                (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label)).value rAdd) x =
              complexIndependentJet word
                ((liftedIndependentJet (T.atlas.raw t.sign label) [slot]).value
                  rSlot.representative) x +
              complexIndependentJet word
                ((mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label).value
                  rMixed'.representative) x := hsplit
          _ = ((L i).raw t.sign label).jet (word ++ [slot]) z +
              ((dBandsAt (p := p) label).map fun q =>
                dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
                  q word z).sum := by
            rw [hslot, hmixedJet])
  · -- The child is absent from the input tail tree: its slot term is the zero constant, and the
    -- input raw at the child vanishes on its domain (`absent_raw`).
    have hnreach : ¬ reachableRawPrefix T.atlas.tree t.sign
        (Nat.lt_succ_iff.mp label.1.isLt) label.2 := fun hr =>
      hT ((deriv_reachableRawPrefix_snoc_iff_local T.atlas.tree t.sign t.band t.prefixValues
        a.val (Nat.succ_le_of_lt t.band.isLt)).mp hr).2
    have hslotZero : derivSlotTerm T.atlas slot t.sign label =
        liftedConstant Tag (n + k) 0 := by
      unfold derivSlotTerm
      rw [if_neg hnreach]
    have hTail0 : ((L i).raw t.sign label).jet (word ++ [slot]) z = 0 := by
      have hopen := (T.atlas.raw t.sign label).domain_open rChild.representative
      have hEv : (T.atlas.raw t.sign label).value rChild.representative =ᶠ[𝓝 x]
          (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds rChild.contains)
          (fun y hy => T.atlas.absent_raw t.sign t.band t.prefixValues a.val hT
            rChild.representative y hy)
      rw [htailJet]
      exact ((complexIndependentJet_eventuallyEq hEv (word ++ [slot])).self_of_nhds).trans
        (dIndepJet_const (word ++ [slot]) x)
    by_cases hle : label.1.val ≤ p.val
    · have heqAtlas : (derivAtlas T slot σ).raw t.sign label =
          liftedConstant Tag (n + k) 0 := by
        rw [(derivAtlas_spec T slot σ).2.2.2 t.sign label]
        unfold derivRaw
        rw [if_pos hle, hslotZero]
      have rConst : RepresentativeAt (liftedConstant Tag (n + k) 0) lift x :=
        ⟨lift, Set.mem_univ _, rfl⟩
      exact htransport heqAtlas.symm rConst (by
        rw [dBandsAt_empty hle]
        simp only [List.map_nil, List.sum_nil, add_zero]
        rw [hTail0]
        exact dIndepJet_const word x)
    · have hqs : ∀ q ∈ dBandsAt (p := p) label, p ≤ q ∧ q.val < label.1.val := by
        intro q hq
        exact dMem_bandsAt hq
      obtain ⟨rMixed, hMixed⟩ := deriv_output_child_band_list_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp ha hz
        (dBandsAt (p := p) label) hqs word
      have hmixedEq : (dBandsAt (p := p) label).foldr
          (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
          (liftedConstant Tag (n + k) 0) =
          mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label := by
        dsimp [mixedRaw, dBandsAt, dPiece, label]
      let rMixed' := rMixed.cast hmixedEq
      let rAdd : AddRep (liftedConstant Tag (n + k) 0)
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) := {
        lift := lift
        repF := lift
        repG := rMixed'.representative
        coherentF := rfl
        coherentG := rMixed'.same_lift }
      let rAddAt : RepresentativeAt
          (liftedAdd (liftedConstant Tag (n + k) 0)
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label)) lift x :=
        ⟨rAdd, ⟨Set.mem_univ _, rMixed'.contains⟩, rfl⟩
      have heqAtlas : (derivAtlas T slot σ).raw t.sign label =
          liftedAdd (liftedConstant Tag (n + k) 0)
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label) := by
        rw [(derivAtlas_spec T slot σ).2.2.2 t.sign label]
        unfold derivRaw
        rw [if_neg hle, hslotZero]
      have hc0 : complexIndependentJet word
          ((liftedConstant Tag (n + k) 0).value rAdd.repF) x = 0 :=
        dIndepJet_const word x
      have hsplit := dAddJet_eq rAdd word ⟨Set.mem_univ _, rMixed'.contains⟩
      have hmixedJet : complexIndependentJet word
          ((mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label).value
            rMixed'.representative) x = ((dBandsAt (p := p) label).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
            q word z).sum :=
        (dCast_jet hmixedEq rMixed word).trans hMixed
      exact htransport heqAtlas.symm rAddAt (by
        calc
          complexIndependentJet word
              ((liftedAdd (liftedConstant Tag (n + k) 0)
                (mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label)).value rAdd) x =
              complexIndependentJet word
                ((liftedConstant Tag (n + k) 0).value rAdd.repF) x +
              complexIndependentJet word
                ((mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label).value
                  rMixed'.representative) x := hsplit
          _ = ((L i).raw t.sign label).jet (word ++ [slot]) z +
              ((dBandsAt (p := p) label).map fun q =>
                dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2
                  q word z).sum := by
            rw [hc0, hTail0, hmixedJet])

set_option maxHeartbeats 2000000 in
/-- The weighted jet of one retained derivative child splits into the weighted slot jet
of the tail raw and the weighted mixed band products. -/
private theorem deriv_output_child_weighted_split
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (a : τ.terms) (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
        complexIndependentJet qp.2
          (((derivAtlas T slot σ).raw t.sign
            (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
          ((A.test i).input z)).sum =
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet
            (qp.2 ++ [slot]) z).sum +
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
          ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
              (PacketLabel.child t.band t.prefixValues a.val).1
              (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum := by
  classical
  let label : PacketLabel m := PacketLabel.child t.band t.prefixValues a.val
  let x := (A.test i).input z
  let weight : List (ComplexDerivativeSlot (n + k)) → ℂ :=
    fun u => transitionWeightJet (E i) t.sign t.band a.val u z
  let childJet : List (ComplexDerivativeSlot (n + k)) → ℂ :=
    fun v => complexIndependentJet v
      (((derivAtlas T slot σ).raw t.sign label).value (w.child a)) x
  let slotJet : List (ComplexDerivativeSlot (n + k)) → ℂ :=
    fun v => ((L i).raw t.sign label).jet (v ++ [slot]) z
  let mixedJet : List (ComplexDerivativeSlot (n + k)) → ℂ :=
    fun v => ((dBandsAt (p := p) label).map fun q =>
      dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign label.1 label.2 q v z).sum
  have hsplit : childJet = fun v => slotJet v + mixedJet v := by
    funext v
    simpa [childJet, slotJet, mixedJet, label, x] using
      deriv_output_child_value_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls L' τ ht hp hτ hz w a v hreach
  have hconv :
      derivTransition_wordConvolution weight childJet word =
        derivTransition_wordConvolution weight slotJet word +
          derivTransition_wordConvolution weight mixedJet word := by
    rw [hsplit]
    exact derivTransition_wordConvolution_add_right weight slotJet mixedJet word
  simpa [derivTransition_wordConvolution, weight, childJet, slotJet, mixedJet, label, x]
    using hconv

set_option maxHeartbeats 2000000 in
/-- Summing the one-child split over the source truncation. -/
private theorem deriv_output_children_weighted_split
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    (∑ a : τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
          complexIndependentJet qp.2
            (((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
            ((A.test i).input z)).sum) =
      (∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet
              (qp.2 ++ [slot]) z).sum) +
      ∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                (PacketLabel.child t.band t.prefixValues a.val).1
                (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _
  exact deriv_output_child_weighted_split (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls L' τ ht hp hτ hz w a word hreach

set_option maxHeartbeats 2000000 in
/-- The output remainder, after the parent expansion, with each retained child split into
its tail slot jet and its mixed band products. -/
private theorem deriv_output_remainder_weighted_split
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum -
      ((∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet
              (qp.2 ++ [slot]) z).sum) +
      ∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                (PacketLabel.child t.band t.prefixValues a.val).1
                (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum) := by
  rw [deriv_output_remainder_parent_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ L Ls L' τ ht hz w word hreach,
    deriv_output_children_weighted_split (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls L' τ ht hp hτ hz w word hreach]

/-- The difference of two real sums is the difference of the two symmetric differences. -/
private theorem deriv_real_sum_sub (s t : Finset ℝ) (f : ℝ → ℂ) :
    (∑ a ∈ s, f a) - (∑ b ∈ t, f b) =
      (∑ a ∈ s \ t, f a) - ∑ b ∈ t \ s, f b := by
  classical
  have hs_sub : s \ (s ∩ t) = s \ t := by
    ext a
    simp [Finset.mem_sdiff, Finset.mem_inter]
  have ht_sub : t \ (s ∩ t) = t \ s := by
    ext a
    simp [Finset.mem_sdiff, Finset.mem_inter]
  have hs := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := s) Finset.inter_subset_left (f := f)
  have ht := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := t) Finset.inter_subset_right (f := f)
  rw [hs_sub] at hs
  rw [ht_sub] at ht
  rw [← hs, ← ht]
  ring

set_option maxHeartbeats 2000000 in
/-- Indices present in both the tail truncation and the output truncation cancel.
What remains is the tail remainder, the two symmetric differences, and the phase-slot sum. -/
private theorem deriv_tail_slot_index_cancel
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z -
      ∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((L i).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).jet (qp.2 ++ [slot]) z).sum =
      tr.remainder i (word ++ [slot]) z +
        (∑ c ∈ tr.truncation.terms \ τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) -
        (∑ c ∈ τ.terms \ tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum := by
  classical
  let slotTerm (c : ℝ) : ℂ :=
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z).sum
  let leftTerm (c : ℝ) : ℂ :=
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c (qp.1 ++ [slot]) z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum
  have htail := deriv_tail_parent_slot_split (tailCover := tailCover) (tailReady := tailReady) (bandStart := bandStart) T slot σ L t ht H K tr word hz
  have htail' :
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z =
        tr.remainder i (word ++ [slot]) z +
          ∑ a : tr.truncation.terms, slotTerm a.val +
          ∑ a : tr.truncation.terms, leftTerm a.val := by
    simpa [slotTerm, leftTerm] using htail
  have hdiff := deriv_real_sum_sub tr.truncation.terms τ.terms slotTerm
  have hτcoe : ∑ a : τ.terms, slotTerm a.val = ∑ c ∈ τ.terms, slotTerm c := by
    simpa using (Finset.sum_coe_sort (s := τ.terms) (f := slotTerm))
  have htrcoe :
      ∑ a : tr.truncation.terms, slotTerm a.val = ∑ c ∈ tr.truncation.terms, slotTerm c := by
    simpa using (Finset.sum_coe_sort (s := tr.truncation.terms) (f := slotTerm))
  have hgoal :
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z -
        ∑ a : τ.terms, slotTerm a.val =
        tr.remainder i (word ++ [slot]) z +
          (∑ c ∈ tr.truncation.terms \ τ.terms, slotTerm c) -
          (∑ c ∈ τ.terms \ tr.truncation.terms, slotTerm c) +
          ∑ a : tr.truncation.terms, leftTerm a.val := by
    calc
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z -
          ∑ a : τ.terms, slotTerm a.val =
          tr.remainder i (word ++ [slot]) z +
            ∑ a : tr.truncation.terms, slotTerm a.val +
            ∑ a : tr.truncation.terms, leftTerm a.val -
            ∑ a : τ.terms, slotTerm a.val := by
        rw [htail']
      _ = tr.remainder i (word ++ [slot]) z +
            (∑ c ∈ tr.truncation.terms, slotTerm c) +
            ∑ a : tr.truncation.terms, leftTerm a.val -
            ∑ c ∈ τ.terms, slotTerm c := by
        rw [htrcoe, hτcoe]
      _ = tr.remainder i (word ++ [slot]) z +
            ((∑ c ∈ tr.truncation.terms, slotTerm c) -
              ∑ c ∈ τ.terms, slotTerm c) +
            ∑ a : tr.truncation.terms, leftTerm a.val := by
        ring
      _ = tr.remainder i (word ++ [slot]) z +
            ((∑ c ∈ tr.truncation.terms \ τ.terms, slotTerm c) -
              ∑ c ∈ τ.terms \ tr.truncation.terms, slotTerm c) +
            ∑ a : tr.truncation.terms, leftTerm a.val := by
        rw [hdiff]
      _ = tr.remainder i (word ++ [slot]) z +
            (∑ c ∈ tr.truncation.terms \ τ.terms, slotTerm c) -
            (∑ c ∈ τ.terms \ tr.truncation.terms, slotTerm c) +
            ∑ a : tr.truncation.terms, leftTerm a.val := by
        ring
  simpa [slotTerm, leftTerm] using hgoal

set_option maxHeartbeats 2000000 in
/-- After the child split, shared truncation indices cancel, and the output remainder is
the tail remainder, the two symmetric differences, the phase-slot sum, the parent bands,
and the mixed child bands. -/
private theorem deriv_output_remainder_index_split
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      (tr.remainder i (word ++ [slot]) z +
        (∑ c ∈ tr.truncation.terms \ τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) -
        (∑ c ∈ τ.terms \ tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum) +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum -
        ∑ a : τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
                dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                  (PacketLabel.child t.band t.prefixValues a.val).1
                  (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum := by
  rw [deriv_output_remainder_weighted_split (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls L' τ ht hp hτ hz w word hreach]
  have hcancel := deriv_tail_slot_index_cancel (tailCover := tailCover) (tailReady := tailReady) (bandStart := bandStart) T slot σ R L ht τ H K tr word hz
  have hregroup :
      ((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum -
        ((∑ a : τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet
                (qp.2 ++ [slot]) z).sum) +
        ∑ a : τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
                dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                  (PacketLabel.child t.band t.prefixValues a.val).1
                  (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum) =
        (((L i).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet (word ++ [slot]) z -
          ∑ a : τ.terms,
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet
                  (qp.2 ++ [slot]) z).sum) +
          ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
              t.prefixValues q word z).sum -
          ∑ a : τ.terms,
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
                  dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                    (PacketLabel.child t.band t.prefixValues a.val).1
                    (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum := by
    ring
  rw [hregroup, hcancel]

/-- The tail remainder at the lowered budget decays at the output budget once the constant
is replaced by its nonnegative part. -/
private theorem deriv_tail_parent_slot_remainder_decay
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ a, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E a)}
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) :
    ‖tr.remainder i (word ++ [slot]) z‖ ≤
      max 0 K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let Lbound := childLowerBound (symAtlas T.atlas σ t.band).tree t.sign t.band 0
  have hS : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hlow := deriv_tail_parent_slot_remainder_bound (bandStart := bandStart) T slot σ t ht H K tr word hword i z hz hH
  have hmax : 0 ≤ max 0 K := le_max_left _ _
  have hKle : K ≤ max 0 K := le_max_right _ _
  have hexp : 0 ≤ Real.exp (-lowBudget t.budget Lbound * S) := Real.exp_nonneg _
  have hstep : K * Real.exp (-lowBudget t.budget Lbound * S) ≤
      max 0 K * Real.exp (-lowBudget t.budget Lbound * S) :=
    mul_le_mul_of_nonneg_right hKle hexp
  have hdecay := deriv_lowBudget_decay_le t.budget Lbound S (max 0 K) hS hmax
  exact hlow.trans (hstep.trans hdecay)

/-- A tail jet at a child omitted by the tail tree vanishes on the evaluation domain. -/
private theorem deriv_tail_raw_jet_absent
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {S : PacketRequest m n k b}
    (L : ∀ i, TailEvalOn S T.atlas (E i))
    {i : ι} (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ T.atlas.tree.children sign j α)
    (z : ℂ) (hz : z ∈ (L i).domain sign (PacketLabel.child j α a))
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((L i).raw sign (PacketLabel.child j α a)).jet word z = 0 := by
  let g := T.atlas.raw sign (PacketLabel.child j α a)
  let ev := (L i).raw sign (PacketLabel.child j α a)
  obtain ⟨Wset, r, _, hzW, _, hlocal⟩ := ev.locally_represented z hz
  have hzmem : z ∈ Wset ∩ (L i).domain sign (PacketLabel.child j α a) := ⟨hzW, hz⟩
  obtain ⟨hdom, heq⟩ := hlocal z hzmem
  have hzero : ∀ y ∈ g.domain r, g.value r y = 0 := by
    intro y hy
    exact T.atlas.absent_raw sign j α a ha r y hy
  have hnear : g.value r =ᶠ[𝓝 ((A.test i).input z)] fun _ => (0 : ℂ) := by
    filter_upwards [(g.domain_open r).mem_nhds hdom] with y hy
    exact hzero y hy
  rw [heq word, (complexIndependentJet_eventuallyEq hnear word).self_of_nhds, dIndepJet_const]

/-- A source-truncation exponent that is not a tail-tree child contributes nothing to the
right-slot sum: its tail jet is zero on the fringe. -/
private theorem deriv_output_nontail_slot_term_zero
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms)
    (hnot : a ∉ T.atlas.tree.children t.sign t.band t.prefixValues)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band a qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet
          (qp.2 ++ [slot]) z).sum = 0 := by
  have huse := deriv_output_childUse_mem T slot σ R ht ha
  have hzdom : z ∈ (L i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
    deriv_eval_child_domain (pointCover := tailCover) (L i) t.sign t.band t.prefixValues a z
      (by simpa [tailRequested] using huse) hz
  have hjet : ∀ v : List (ComplexDerivativeSlot (n + k)),
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet v z = 0 := by
    intro v
    exact deriv_tail_raw_jet_absent T L t.sign t.band t.prefixValues a hnot z hzdom v
  exact dMap_sum_zero (wordSplits word) _ fun qp _ => by rw [hjet]; simp

/-- A tail-tree child omitted by the output truncation lies at or beyond the output cutoff. -/
private theorem deriv_tail_only_exponent_gap
    {t : TransitionRequest m} {a : ℝ}
    (hchild : a ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (hnot : a ∉ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms) :
    max 0 t.budget + 1 ≤ a := by
  have hderiv : a ∈ (derivAtlas T slot σ).tree.children t.sign t.band t.prefixValues := by
    rw [(derivAtlas_spec T slot σ).1]
    exact Or.inl hchild
  exact deriv_source_omitted_child_gap (T := (derivAtlas T slot σ).tree)
    t.sign t.band t.prefixValues t.budget a hderiv hnot

/-- One past the output cutoff clears the eighth-loss margin of a weighted child. -/
private theorem deriv_cutoff_covers_eighth_loss (M a : ℝ)
    (ha : max 0 M + 1 ≤ a) : M + 2 * (1 / 8 : ℝ) ≤ a := by
  have hM : M ≤ max 0 M := le_max_right _ _
  linarith

/-- A tail child below the lowered parent cutoff is requested on its parent fringe. -/
private theorem deriv_tail_truncation_child_use_mem
    (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {a : ℝ}
    (hchild : a ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (hcut : a < max 0 (lowBudget t.budget
      (childLowerBound (symAtlas T.atlas σ t.band).tree t.sign t.band 0)) + 1) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  classical
  let u : TransitionRequest m := ⟨t.sign, t.band, t.prefixValues,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
      t.sign t.band 0)⟩
  have hu : u ∈ derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t := by
    unfold derivTailTransitions
    exact List.mem_cons_self
  have hterms : a ∈ (sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues
      u.budget).terms :=
    ((sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues u.budget).exact_terms
      a).mpr ⟨hchild, hcut⟩
  exact deriv_tail_transition_childUse_mem T slot σ R ht hu hterms

/-- A subword of an output derivative, with the slot appended, is a tail derivative. -/
private theorem deriv_slot_split_word_mem
    (R : PacketRequest m n k b)
    {word u : List (ComplexDerivativeSlot (n + k))}
    (hword : word ∈ R.derivatives) (hu : List.Sublist u word) :
    u ++ [slot] ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives :=
  slot_derivative_mem T slot σ R (R.derivatives_sublist word hword u hu)

/-- An index of the tail truncation outside the output truncation is a tail child
at or beyond the output cutoff. -/
private theorem deriv_tail_only_index_gap
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms \ τ.terms) :
    max 0 t.budget + 1 ≤ c := by
  have hmem := (tr.truncation.exact_terms c).mp (Finset.mem_sdiff.mp hc).1
  have hnot : c ∉ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms := by
    simpa [hτ] using (Finset.mem_sdiff.mp hc).2
  exact deriv_tail_only_exponent_gap T slot σ hmem.1 hnot

/-- One right-slot term whose exponent clears the output budget by `2η` decays at that budget. -/
private theorem deriv_large_slot_term_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} {c η Kw Kc : ℝ}
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (hmargin : t.budget + 2 * η ≤ c)
    (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc)
    (hscale : 0 ≤ (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)
    (hweight : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet (E i) t.sign t.band c qp.1 z‖ ≤
        Kw * Real.exp (-(c - η) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hchild : ∀ qp ∈ wordSplits word,
      ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z‖ ≤
        Kc * Real.exp (η *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Kc) * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  deriv_weighted_child_jet_norm_le (E i) t.sign t.band c word z
    (fun u => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
      (u ++ [slot]) z)
    hKw hKc hscale hmargin hweight hchild

/-- The lowered budget is at least one past the output budget. -/
private theorem deriv_lowBudget_past_output (M L : ℝ) :
    max 0 M + 1 ≤ lowBudget M L := by
  unfold lowBudget
  have hmin : min 0 L ≤ 0 := min_le_left _ _
  linarith

/-- A tail child of the output truncation is retained by the tail truncation:
the tail cutoff is strictly deeper than the lowered budget, which already
passes the output cutoff. -/
private theorem deriv_output_tail_child_retained
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ τ.terms)
    (htail : c ∈ T.atlas.tree.children t.sign t.band t.prefixValues) :
    c ∈ tr.truncation.terms := by
  have hcut : c < max 0 t.budget + 1 := by
    have hterms := ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).exact_terms c).mp (by simpa [hτ] using hc)
    exact hterms.2
  have hlow := deriv_lowBudget_past_output t.budget
    (childLowerBound (symAtlas T.atlas σ t.band).tree t.sign t.band 0)
  have hdeeper := tr.truncation.deeper
  have hbelow : c < tr.truncation.cutoff := by linarith
  exact (tr.truncation.exact_terms c).mpr ⟨htail, hbelow⟩

/-- Every index of the output truncation outside the tail truncation fails to be a
tail child, so its right-slot sum vanishes. -/
private theorem deriv_output_only_slot_term_zero
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (word : List (ComplexDerivativeSlot (n + k)))
    {c : ℝ} (hc : c ∈ τ.terms \ tr.truncation.terms) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z).sum = 0 := by
  have hτmem : c ∈ τ.terms := (Finset.mem_sdiff.mp hc).1
  have hnotTail : c ∉ T.atlas.tree.children t.sign t.band t.prefixValues := by
    intro htail
    exact (Finset.mem_sdiff.mp hc).2
      (deriv_output_tail_child_retained T slot σ R τ hτ H K tr hτmem htail)
  have hsource : c ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms := by simpa [hτ] using hτmem
  exact deriv_output_nontail_slot_term_zero (tailCover := tailCover) T slot σ R L ht hsource hnotTail hz word

/-- A tail-only right-slot term decays at the output budget when each slot-extended
subword of the child grows at most by an eighth and each weight subword loses at most an eighth. -/
private theorem deriv_tail_only_weighted_slot_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    {c : ℝ} (hc : c ∈ tr.truncation.terms \ τ.terms)
    (G Bweight D : ℝ)
    (hchildPoint : ∀ u, u ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + G))
    (hweightPoint : ∀ u, List.Sublist u word →
        ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
            Bweight D *
            Real.exp (-(c - 1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    let Kw := ((wordSplits word).map fun qp =>
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
        Bweight D).sum
    ‖((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Real.exp G) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  intro Kw
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hKw : 0 ≤ Kw := by
    dsimp [Kw]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hx
    exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
  have hgap := deriv_tail_only_index_gap T slot σ R τ hτ H K tr hc
  have hmargin := deriv_cutoff_covers_eighth_loss t.budget c hgap
  have hscale : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hweight : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet (E i) t.sign t.band c qp.1 z‖ ≤
        Kw * Real.exp (-(c - 1 / 8) * S) := by
    intro qp hqp
    have hsub := (wordSplits_sublist word qp hqp).1
    have hfac :
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
          Bweight D ≤ Kw := by
      dsimp [Kw]
      refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨qp, hqp, rfl⟩)
      intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
    exact (hweightPoint qp.1 hsub).trans
      (mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _))
  have hchild : ∀ qp ∈ wordSplits word,
      ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z‖ ≤
        Real.exp G * Real.exp ((1 / 8) * S) := by
    intro qp hqp
    have hmem := deriv_slot_split_word_mem T slot σ R hword
      (wordSplits_sublist word qp hqp).2
    calc
      _ ≤ Real.exp ((1 / 8) * S + G) := hchildPoint _ hmem
      _ = Real.exp G * Real.exp ((1 / 8) * S) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hdecay := deriv_large_slot_term_decay T slot σ R L word
    (c := c) (η := 1 / 8) (Kw := Kw) (Kc := Real.exp G)
    hmargin hKw (Real.exp_nonneg _) hscale hweight hchild
  simpa [S] using hdecay

/-- A child retained by the tail truncation has a use on the fringe of the tail request. -/
private theorem deriv_tail_only_child_use_of_index
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms) :
    (⟨t.sign, PacketLabel.child t.band t.prefixValues c, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses := by
  have hchild := (tr.truncation.exact_terms c).mp hc |>.1
  have hcut := tr.truncation_terms c hc
  exact deriv_tail_truncation_child_use_mem T slot σ R ht hchild hcut

/-- The right-slot sum over the output truncation outside the tail truncation is zero. -/
private theorem deriv_output_only_slot_sum_zero
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∑ c ∈ τ.terms \ tr.truncation.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
            (qp.2 ++ [slot]) z).sum = 0 := by
  refine Finset.sum_eq_zero ?_
  intro c hc
  exact deriv_output_only_slot_term_zero (tailCover := tailCover) T slot σ R L ht τ hτ H K tr hz word hc

/-- A finite sum of slot terms decays at the output budget once each term does. -/
private theorem deriv_finset_slot_sum_decay
    (terms : Finset ℝ) (slotTerm : ℝ → ℂ) (Kc : ℝ → ℝ) (budget S : ℝ)
    (hterm : ∀ c ∈ terms, ‖slotTerm c‖ ≤ Kc c * Real.exp (-budget * S)) :
    ‖∑ c ∈ terms, slotTerm c‖ ≤
      (∑ c ∈ terms, Kc c) * Real.exp (-budget * S) := by
  calc
    ‖∑ c ∈ terms, slotTerm c‖ ≤ ∑ c ∈ terms, ‖slotTerm c‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ terms, Kc c * Real.exp (-budget * S) := Finset.sum_le_sum hterm
    _ = (∑ c ∈ terms, Kc c) * Real.exp (-budget * S) := by rw [← Finset.sum_mul]

/-- A tail-only slot term on the output fringe decays once every tail-request word of the
child obeys the later-child bound and every derivative subword of the test request obeys
the eighth-loss weight bound. -/
private theorem deriv_tail_only_requested_slot_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (_ht : t ∈ R.transitions)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ R.derivatives) (hwordW : word ∈ W.derivatives)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    {c : ℝ} (hc : c ∈ tr.truncation.terms \ τ.terms)
    (G Bweight D : ℝ)
    (hLater : ∀ u, u ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + G))
    (hWeightFam : ∀ u, u ∈ W.derivatives →
        ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
            Bweight D *
            Real.exp (-(c - 1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    let Kw := ((wordSplits word).map fun qp =>
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
        Bweight D).sum
    ‖((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Real.exp G) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine deriv_tail_only_weighted_slot_decay T slot σ R L τ hτ H K tr word hword hz hc
    G Bweight D hLater ?_
  intro u hu
  exact hWeightFam u (W.derivatives_sublist word hwordW u hu)

/-- A child retained by the tail truncation is a fringe use of the tail request,
so the output fringe lies in its evaluation domain. -/
private theorem deriv_tail_only_child_domain
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    z ∈ (L i).domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
  classical
  let u : TransitionRequest m := ⟨t.sign, t.band, t.prefixValues,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
      t.sign t.band 0)⟩
  have hu : u ∈ derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t := by
    unfold derivTailTransitions
    exact List.mem_cons_self
  have hchild := (tr.truncation.exact_terms c).mp hc |>.1
  have hcut := tr.truncation_terms c hc
  have hterms : c ∈ (sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues
      u.budget).terms :=
    ((sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues u.budget).exact_terms
      c).mpr ⟨hchild, hcut⟩
  have huse := deriv_tail_transition_childUse_mem T slot σ R ht hu hterms
  exact deriv_eval_child_domain (pointCover := tailCover) (L i) t.sign t.band t.prefixValues c z
    (by simpa [tailRequested] using huse) hz

/-- A label of the derivative tail request remains a label of the derivative demand. -/
private theorem deriv_tail_request_label_in_demand
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {sign : Bool} {α : PacketLabel m}
    (hlabel : (sign, α) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).labels) :
    (sign, α) ∈ (derivDemand T slot σ R hR).labels := by
  have hdem : (sign, α) ∈ (derivTailDemand T slot σ R hR).labels :=
    (T.demand_refines (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
      ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR)).1
      (Finset.mem_union_left _ hlabel)
  exact (unionReq_refines_left
      (unionReq (tailRequested p π R) (derivTailDemand T slot σ R hR))
      (symbolDemands T slot σ R)).1
    ((unionReq_refines_right (tailRequested p π R)
      (derivTailDemand T slot σ R hR)).1 hdem)

/-- Below the last band, each tail-request word of a retained tail child grows by at most
an eighth on the output fringe. -/
private theorem deriv_tail_only_later_jet
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (hj : t.band.val + 1 < m)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    (G : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
      (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - R.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    {i : ι} {z : ℂ}
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hH : Hlater.Ready (A.test i).path z.re)
    {u : List (ComplexDerivativeSlot (n + k))}
    (hu : u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives) :
    ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
      Real.exp ((1 / 8) *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + G) := by
  have huse := deriv_tail_only_child_use_of_index T slot σ R ht H K tr hc
  exact hLater i t.sign t.band hj t.prefixValues c huse u hu z hz bandStart hB hH

/-- The right-slot sum over the tail truncation outside the output truncation decays at the
output budget once each such child grows by an eighth on tail-request words and each
derivative of the test request loses at most an eighth. -/
private theorem deriv_tail_only_slot_sum_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ R.derivatives) (hwordW : word ∈ W.derivatives)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (G Bweight D : ℝ)
    (hLater : ∀ c, c ∈ tr.truncation.terms \ τ.terms →
      ∀ u, u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + G))
    (hWeightFam : ∀ c, c ∈ tr.truncation.terms \ τ.terms →
      ∀ u, u ∈ W.derivatives →
        ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
            Bweight D *
            Real.exp (-(c - 1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖∑ c ∈ tr.truncation.terms \ τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
            (qp.2 ++ [slot]) z).sum‖ ≤
      (∑ c ∈ tr.truncation.terms \ τ.terms,
        (2 : ℝ) ^ word.length *
          ((wordSplits word).map fun qp =>
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
              Bweight D).sum *
          Real.exp G) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine deriv_finset_slot_sum_decay (tr.truncation.terms \ τ.terms)
    (fun c => ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c qp.1 z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
          (qp.2 ++ [slot]) z).sum)
    (fun c => (2 : ℝ) ^ word.length *
      ((wordSplits word).map fun qp =>
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
          Bweight D).sum *
      Real.exp G)
    t.budget
    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re ?_
  intro c hc
  simpa using deriv_tail_only_requested_slot_decay T slot σ R L ht τ hτ H K tr word hword
    hwordW hz hc G Bweight D (hLater c hc) (hWeightFam c hc)

/-- Below the last band the tail-only slot sum decays at the output budget. -/
private theorem deriv_tail_only_nonterminal_slot_sum_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (hj : t.band.val + 1 < m)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ R.derivatives) (hwordW : word ∈ W.derivatives)
    {i : ι} {z : ℂ}
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (G Bweight D : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
      (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - R.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hH : Hlater.Ready (A.test i).path z.re)
    (hWeightFam : ∀ c, c ∈ tr.truncation.terms \ τ.terms →
      ∀ u, u ∈ W.derivatives →
        ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
            Bweight D *
            Real.exp (-(c - 1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖∑ c ∈ tr.truncation.terms \ τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
            (qp.2 ++ [slot]) z).sum‖ ≤
      (∑ c ∈ tr.truncation.terms \ τ.terms,
        (2 : ℝ) ^ word.length *
          ((wordSplits word).map fun qp =>
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
              Bweight D).sum *
          Real.exp G) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine deriv_tail_only_slot_sum_decay T slot σ R L ht τ hτ H K tr word hword hwordW hz
    G Bweight D ?_ hWeightFam
  intro c hc u hu
  exact deriv_tail_only_later_jet (bandStart := bandStart) T slot σ R L ht hj H K tr (Finset.mem_sdiff.mp hc).1
    G Hlater hLater hz hB hH hu

/-- On the owning fringe, an eighth-loss weight bound for every derivative of the test
request is the below-side bound. -/
private theorem deriv_eighth_weight_on_fringe
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (Bweight : ℝ)
    (hweight : ∀ (i : ι) (sign : Bool) (j : Fin m) (c : ℝ)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ W.derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).belowSide →
          B.threshold.Ready (A.test i).path z.re →
          (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
            (A.test i).path z.re →
          ‖transitionWeightJet (E i) sign j c word z‖ ≤
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j word c Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(c - 1 / 8) *
                (((A.test i).geometry.determination sign j).scale j z).re))
    {i : ι} {sign : Bool} {j : Fin m} {c : ℝ} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).fringe)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hReady : (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
      (A.test i).path z.re) :
    ∀ u, u ∈ W.derivatives →
      ‖transitionWeightJet (E i) sign j c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j u c Bweight
          (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination sign j).scale j z).re) := by
  intro u hu
  exact hweight i sign j c u hu z (BandRoom.fringe_subset_belowSide _ hz) hB hReady

/-- The ordinary-coefficient bound of one terminal tail label at one tail-request word. -/
private noncomputable def deriv_terminal_tail_boundAt
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (hW : (derivLeafDemand T slot σ R hR).Refines W)
    (x : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)))
    (hx : x.1 ∈ derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R ∧
      x.1.2.1.val = m ∧
      x.2 ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives) : ℝ := by
  let ν := castLeaf x.1.2 hx.2.1
  have hleaf : x.1.2 = PacketLabel.leaf m ν :=
    Hilbert16.PacketCalculus.packetLabel_eq_leaf' x.1.2 hx.2.1
  have hlabel : (x.1.1, PacketLabel.leaf m ν) ∈ derivCutLabels T slot σ R :=
    Finset.mem_union_left _ (hleaf ▸ hx.1)
  have hV : T.atlas ∈ derivLeafAtlases T slot σ := by
    unfold derivLeafAtlases
    exact List.mem_cons_self
  exact (terminal_deriv_leaf_jet_bound T slot σ (R := R) hR hV hW A E L x.1.1 ν hlabel x.2).choose

/-- The chosen terminal bound is nonnegative. -/
private theorem deriv_terminal_tail_boundAt_nonneg
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (hW : (derivLeafDemand T slot σ R hR).Refines W)
    (x : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)))
    (hx : x.1 ∈ derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R ∧
      x.1.2.1.val = m ∧
      x.2 ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives) :
    0 ≤ deriv_terminal_tail_boundAt T slot σ R hR L hW x hx := by
  let ν := castLeaf x.1.2 hx.2.1
  have hleaf : x.1.2 = PacketLabel.leaf m ν :=
    Hilbert16.PacketCalculus.packetLabel_eq_leaf' x.1.2 hx.2.1
  have hlabel : (x.1.1, PacketLabel.leaf m ν) ∈ derivCutLabels T slot σ R :=
    Finset.mem_union_left _ (hleaf ▸ hx.1)
  have hV : T.atlas ∈ derivLeafAtlases T slot σ := by
    unfold derivLeafAtlases
    exact List.mem_cons_self
  change 0 ≤ (terminal_deriv_leaf_jet_bound T slot σ (R := R) hR hV hW A E L x.1.1 ν hlabel x.2).choose
  exact (terminal_deriv_leaf_jet_bound T slot σ (R := R) hR hV hW A E L x.1.1 ν hlabel x.2).choose_spec.1

/-- The chosen terminal bound controls the jet on the evaluation domain. -/
private theorem deriv_terminal_tail_boundAt_spec
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (hW : (derivLeafDemand T slot σ R hR).Refines W)
    (x : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)))
    (hx : x.1 ∈ derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R ∧
      x.1.2.1.val = m ∧
      x.2 ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives)
    (i : ι) (z : ℂ) (hdom : z ∈ (L i).domain x.1.1 x.1.2)
    (hroom : ∃ j, z ∈ ((A.test i).geometry.room x.1.1 j).domain) :
    logPlusNorm (((L i).raw x.1.1 x.1.2).jet x.2 z) ≤
      deriv_terminal_tail_boundAt T slot σ R hR L hW x hx := by
  let ν := castLeaf x.1.2 hx.2.1
  have hleaf : x.1.2 = PacketLabel.leaf m ν :=
    Hilbert16.PacketCalculus.packetLabel_eq_leaf' x.1.2 hx.2.1
  have hlabel : (x.1.1, PacketLabel.leaf m ν) ∈ derivCutLabels T slot σ R :=
    Finset.mem_union_left _ (hleaf ▸ hx.1)
  have hV : T.atlas ∈ derivLeafAtlases T slot σ := by
    unfold derivLeafAtlases
    exact List.mem_cons_self
  dsimp only [deriv_terminal_tail_boundAt]
  obtain ⟨j, hj⟩ := hroom
  have hdomLeaf : z ∈ (L i).domain x.1.1 (PacketLabel.leaf m ν) := hleaf ▸ hdom
  have hbound := (terminal_deriv_leaf_jet_bound T slot σ (R := R) hR hV hW A E L x.1.1 ν hlabel
    x.2).choose_spec.2 i j x.1.1 z hj hdomLeaf
  have hjetEq : ((L i).raw x.1.1 x.1.2).jet x.2 z =
      ((L i).raw x.1.1 (PacketLabel.leaf m ν)).jet x.2 z :=
    congrArg (fun α => ((L i).raw x.1.1 α).jet x.2 z) hleaf
  rw [hjetEq]
  exact hbound

/-- One constant bounds every terminal label of the tail request, at every tail-request word. -/
private theorem deriv_terminal_tail_bound
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (hW : (derivLeafDemand T slot σ R hR).Refines W) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (sign : Bool) (ν : Space m),
        (sign, PacketLabel.leaf m ν) ∈
          derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R →
        ∀ word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives,
          ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
            (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
            logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let S := derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R
  let keys := derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R
  let words := S.derivatives
  let f : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)) → ℝ := fun x =>
    if hx : x.1 ∈ keys ∧ x.1.2.1.val = m ∧ x.2 ∈ words then
      deriv_terminal_tail_boundAt T slot σ R hR L hW x hx
    else 0
  have hfNonneg : ∀ x, 0 ≤ f x := by
    intro x
    simp only [f]
    split_ifs with hx
    · exact deriv_terminal_tail_boundAt_nonneg T slot σ R hR L hW x hx
    · exact le_rfl
  refine ⟨∑ x ∈ keys ×ˢ words, f x, Finset.sum_nonneg fun x _ => hfNonneg x, ?_⟩
  intro sign ν hlabel word hword i z hdom hroom
  let x := ((sign, PacketLabel.leaf m ν), word)
  have hx : x.1 ∈ keys ∧ x.1.2.1.val = m ∧ x.2 ∈ words :=
    ⟨hlabel, by simp [x, PacketLabel.leaf], hword⟩
  have hlog := deriv_terminal_tail_boundAt_spec T slot σ R hR L hW x hx i z hdom hroom
  have hfx : f x = deriv_terminal_tail_boundAt T slot σ R hR L hW x hx := by
    dsimp only [f]
    rw [dif_pos hx]
  have hmem : x ∈ keys ×ˢ words := Finset.mem_product.mpr ⟨hlabel, hword⟩
  exact hlog.trans (by rw [← hfx]; exact Finset.single_le_sum (fun y _ => hfNonneg y) hmem)

private theorem deriv_tail_request_child_coeffKey_mem (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {u : TransitionRequest m}
    (hu : u ∈ derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t) {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T.atlas.tree u.sign u.band u.prefixValues u.budget).terms) :
    (u.sign, PacketLabel.child u.band u.prefixValues a) ∈
      derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R := by
  classical
  exact Finset.mem_union_right _ (mem_derivativeUseKeys.mpr
    ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht,
      List.mem_flatMap.mpr ⟨u, hu, deriv_transition_childUse_mem ha⟩⟩), rfl⟩)


/-- A retained tail child, terminal or not, grows by at most an eighth plus the larger of
the later-child constant and the terminal constant. -/
private theorem deriv_tail_retained_child_exp
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    (G Mleaf : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (_hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
      (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - R.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    (hTerminal : ∀ (sign : Bool) (ν : Space m),
      (sign, PacketLabel.leaf m ν) ∈
        derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R →
      ∀ word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives,
        ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
          (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
          logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ Mleaf)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hH : Hlater.Ready (A.test i).path z.re)
    {u : List (ComplexDerivativeSlot (n + k))}
    (hu : u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives) :
    ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
      Real.exp ((1 / 8) *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
          max G Mleaf) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hscale : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  by_cases hlast : t.band.val + 1 = m
  · let childLabel := PacketLabel.child t.band t.prefixValues c
    let ν := castLeaf childLabel hlast
    have hleaf : childLabel = PacketLabel.leaf m ν :=
      Hilbert16.PacketCalculus.packetLabel_eq_leaf' childLabel hlast
    let source : TransitionRequest m := ⟨t.sign, t.band, t.prefixValues,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree t.sign t.band 0)⟩
    have hsource : source ∈ derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t :=
      List.mem_cons_self
    have term : c ∈ (sourcePrefixTruncation T.atlas.tree source.sign source.band
        source.prefixValues source.budget).terms :=
      ((sourcePrefixTruncation T.atlas.tree source.sign source.band
        source.prefixValues source.budget).exact_terms c).mpr
          ⟨((tr.truncation.exact_terms c).mp hc).1, tr.truncation_terms c hc⟩
    have hlabelLeaf : (t.sign, PacketLabel.leaf m ν) ∈
        derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R := by
      rw [← hleaf]
      exact deriv_tail_request_child_coeffKey_mem T slot σ R ht hsource term
    have hdom := deriv_tail_only_child_domain (tailCover := tailCover) T slot σ R L ht H K tr hc hz
    have hdomLeaf : z ∈ (L i).domain t.sign (PacketLabel.leaf m ν) := hleaf ▸ hdom
    have hlog := hTerminal t.sign ν hlabelLeaf u hu i z hdomLeaf ⟨t.band, hz.1⟩
    have hlog' : logPlusNorm (((L i).raw t.sign childLabel).jet u z) ≤ Mleaf := by
      rw [hleaf]
      exact hlog
    calc
      ‖((L i).raw t.sign childLabel).jet u z‖ ≤
          Real.exp (logPlusNorm (((L i).raw t.sign childLabel).jet u z)) :=
        deriv_norm_le_exp_logPlusNorm _
      _ ≤ Real.exp Mleaf := Real.exp_le_exp.mpr hlog'
      _ ≤ Real.exp ((1 / 8) * S + max G Mleaf) := by
        apply Real.exp_le_exp.mpr
        have hM : Mleaf ≤ max G Mleaf := le_max_right _ _
        have heighth : (0 : ℝ) ≤ 1 / 8 := by norm_num
        nlinarith [mul_nonneg heighth hscale]
  · have hj : t.band.val + 1 < m := by omega
    have hjet := deriv_tail_only_later_jet (bandStart := bandStart) T slot σ R L ht hj H K tr hc G Hlater hLater
      hz hB hH hu
    have hGmax : G ≤ max G Mleaf := le_max_left _ _
    exact hjet.trans (Real.exp_le_exp.mpr (by
      simpa [S] using add_le_add_left hGmax ((1 / 8) * S)))

/-- On every band the tail-only slot sum decays at the output budget. The child jets use
the larger of the later-child constant and the terminal constant, and the weights lose
at most an eighth on the fringe. -/
private theorem deriv_tail_only_uniform_slot_sum_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ R.derivatives) (hwordW : word ∈ W.derivatives)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (G Mleaf Bweight : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (_hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
      (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - R.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    (hTerminal : ∀ (sign : Bool) (ν : Space m),
      (sign, PacketLabel.leaf m ν) ∈
        derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R →
      ∀ word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives,
        ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
          (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
          logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ Mleaf)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hH : Hlater.Ready (A.test i).path z.re)
    (hweight : ∀ (i : ι) (sign : Bool) (j : Fin m) (c : ℝ)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ W.derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).belowSide →
          B.threshold.Ready (A.test i).path z.re →
          (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
            (A.test i).path z.re →
          ‖transitionWeightJet (E i) sign j c word z‖ ≤
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j word c Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(c - 1 / 8) *
                (((A.test i).geometry.determination sign j).scale j z).re))
    (hReady : (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
      (A.test i).path z.re) :
    ‖∑ c ∈ tr.truncation.terms \ τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet
            (qp.2 ++ [slot]) z).sum‖ ≤
      (∑ c ∈ tr.truncation.terms \ τ.terms,
        (2 : ℝ) ^ word.length *
          ((wordSplits word).map fun qp =>
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
              Bweight (((m : ℝ) + 1) * Real.exp 1)).sum *
          Real.exp (max G Mleaf)) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine deriv_tail_only_slot_sum_decay T slot σ R L ht τ hτ H K tr word hword hwordW hz
    (max G Mleaf) Bweight (((m : ℝ) + 1) * Real.exp 1) ?_ ?_
  · intro c hc u hu
    exact deriv_tail_retained_child_exp (tailCover := tailCover) (bandStart := bandStart) T slot σ R L ht H K tr
      (Finset.mem_sdiff.mp hc).1 G Mleaf Hlater hLater hTerminal hz hB hH hu
  · intro c _hc u hu
    exact deriv_eighth_weight_on_fringe (c := c) Bweight hweight hz hB hReady u hu

set_option maxHeartbeats 2000000 in
/-- One phase-slot sum of a retained tail child is the word-jet of that child's
exponent times the phase times the band symbol times the child. -/
private theorem deriv_tail_left_slot_symbol_at
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).Representative)
    (hUchild : U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).domain child)
    (hchildTag : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).tag child =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c (qp.1 ++ [slot]) z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum =
      complexIndependentJet word (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)) *
          (((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).value
            (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative y)) *
          ((T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).value child y))
        ((A.test i).input z) := by
  classical
  let u : TransitionRequest m := ⟨t.sign, t.band, t.prefixValues,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
      t.sign t.band 0)⟩
  have hu : u ∈ derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t := by
    unfold derivTailTransitions
    exact List.mem_cons_self
  have hchildTree := (tr.truncation.exact_terms c).mp hc |>.1
  have hcut := tr.truncation_terms c hc
  have hterms : c ∈ (sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues
      u.budget).terms :=
    ((sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues u.budget).exact_terms
      c).mpr ⟨hchildTree, hcut⟩
  have huse0 := deriv_tail_transition_childUse_mem T slot σ R ht hu hterms
  have huse : (⟨t.sign, PacketLabel.child t.band t.prefixValues c, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).domainUses := by
    simpa [tailRequested] using huse0
  have hchildDom : (A.test i).input z ∈
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).domain child :=
    hUchild hxU
  have hrate : (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate :=
    hUrate hxU
  exact deriv_left_slot_symbol_one (pointCover := tailCover) (L i) t.sign t.band t.prefixValues c z hz huse child
    hchildDom hchildTag
    ((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩) slot ((σ t.band hp).actual t.sign)
    (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative
    (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).same_lift
    (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).contains
    rate hrate hrateTag U hU hUchild hxU hUrate word

set_option maxHeartbeats 2000000 in
/-- The phase-slot sum over a tail truncation is the sum of the symbol-weighted child jets.
Each child uses the representative selected with the truncation. -/
private theorem deriv_tail_left_slot_symbol_family
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∑ a : tr.truncation.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum =
      ∑ a : tr.truncation.terms,
        complexIndependentJet word (fun y =>
          ((a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
            Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)) *
            (((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).value
              (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative y)) *
            ((T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (child a) y))
          ((A.test i).input z) := by
  classical
  refine Finset.sum_congr rfl ?_
  intro a _
  exact deriv_tail_left_slot_symbol_at (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp H K tr a.property hz
    U hU hxU (child a) (hUchild a) (hchildTag a) rate hUrate hrateTag word

/-- The root jet of the band symbol expands by its transition at the budget lowered
by the output tail. -/
private theorem deriv_symbol_parent_expansion
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (ownReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((Ls i t.band hp).raw t.sign ⟨t.band.castSucc, 0⟩).jet word z =
      trs.remainder i word z +
        ∑ a : trs.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((Ls i t.band hp).raw t.sign
                (PacketLabel.child t.band (0 : Space t.band.val) a.val)).jet qp.2 z).sum := by
  let u : TransitionRequest m :=
    ⟨t.sign, t.band, 0,
      lowBudget t.budget
        (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩
  let tr : TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp) u H K :=
    { truncation := trs.truncation
      truncation_terms := trs.truncation_terms
      remainder := trs.remainder
      local_remainder := trs.local_remainder
      estimate := trs.estimate }
  have hu : u ∈ derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π t.band t := by
    unfold derivSymbolTransitions
    rw [if_pos rfl]
    simp [u]
  refine deriv_transition_parent_expansion_gen (pointCover := (symbolsCover t.band hp)) (bandStart := bandStart) (gateReady := ownReady) (T := A.test i)
    (fun a => Ls a t.band hp) tr ?_ ?_ word hz
  · exact deriv_symbol_parent_label_mem T slot σ R t.band ht hu
  · intro a
    have hchild : a.val ∈ (σ t.band hp).atlas.tree.children t.sign t.band 0 :=
      ((tr.truncation.exact_terms a.val).mp a.property).1
    have hcut : a.val < max 0 u.budget + 1 := tr.truncation_terms a.val a.property
    have hsource : a.val ∈ (sourcePrefixTruncation (symAtlas T.atlas σ t.band).tree
        u.sign u.band u.prefixValues u.budget).terms := by
      have htree : (symAtlas T.atlas σ t.band).tree = (σ t.band hp).atlas.tree := by
        simp [symAtlas, hp]
      have hmem : a.val ∈ (sourcePrefixTruncation (σ t.band hp).atlas.tree
          u.sign u.band u.prefixValues u.budget).terms :=
        ((sourcePrefixTruncation (σ t.band hp).atlas.tree u.sign u.band
          u.prefixValues u.budget).exact_terms a.val).mpr ⟨hchild, hcut⟩
      exact htree.symm ▸ hmem
    exact deriv_symbol_transition_childUse_mem T slot σ R t.band ht hu hsource

/-- The jet of the symbol root representative is the symbol transition's expansion. -/
private theorem deriv_symbol_root_expansion
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (ownReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    complexIndependentJet word
      (((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).value
        (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative)
      ((A.test i).input z) =
      trs.remainder i word z +
        ∑ a : trs.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((Ls i t.band hp).raw t.sign
                (PacketLabel.child t.band (0 : Space t.band.val) a.val)).jet qp.2 z).sum := by
  rw [deriv_symbol_root_eval_jet (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz word]
  exact deriv_symbol_parent_expansion (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ R Ls t ht hp H K trs word hz

/-- Convolution on the right distributes over a finite sum. -/
private theorem derivTransition_wordConvolution_finset_sum
    {d : ℕ} {α : Type*} (s : Finset α)
    (f : List (ComplexDerivativeSlot d) → ℂ)
    (g : α → List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution f (fun u => ∑ a ∈ s, g a u) word =
      ∑ a ∈ s, derivTransition_wordConvolution f (g a) word := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [derivTransition_wordConvolution]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [derivTransition_wordConvolution_add_right, ih]

/-- Convolution on the left distributes over a finite sum. -/
private theorem derivTransition_wordConvolution_finset_sum_left
    {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → List (ComplexDerivativeSlot d) → ℂ)
    (g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution (fun u => ∑ a ∈ s, f a u) g word =
      ∑ a ∈ s, derivTransition_wordConvolution (f a) g word := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [derivTransition_wordConvolution]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [derivTransition_wordConvolution_add_left, ih]

/-- A convolution against a sum of a remainder and a finite family splits into those pieces. -/
private theorem derivTransition_wordConvolution_split_sum
    {d : ℕ} {α : Type*} (s : Finset α)
    (A R : List (ComplexDerivativeSlot d) → ℂ)
    (F : α → List (ComplexDerivativeSlot d) → ℂ)
    (B : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution
        (fun u => derivTransition_wordConvolution A
          (fun v => R v + ∑ a ∈ s, F a v) u) B word =
      derivTransition_wordConvolution (derivTransition_wordConvolution A R) B word +
        ∑ a ∈ s,
          derivTransition_wordConvolution (derivTransition_wordConvolution A (F a)) B word := by
  classical
  have hinner :
      (fun u => derivTransition_wordConvolution A (fun v => R v + ∑ a ∈ s, F a v) u) =
        fun u => derivTransition_wordConvolution A R u +
          ∑ a ∈ s, derivTransition_wordConvolution A (F a) u := by
    funext u
    rw [derivTransition_wordConvolution_add_right, derivTransition_wordConvolution_finset_sum]
  rw [hinner, derivTransition_wordConvolution_add_left,
    derivTransition_wordConvolution_finset_sum_left]

/-- The product of two phase factors is the phase at the sum of the rates. -/
private theorem deriv_phase_rate_mul
    {d : ℕ} (Λ : ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U)
    (b s : ℝ) (x : ComplexSpace d) (hx : x ∈ U)
    (word : List (ComplexDerivativeSlot d)) :
    ((wordSplits word).map fun qp =>
      complexIndependentJet qp.1 (fun y =>
        (b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) x *
      complexIndependentJet qp.2 (fun y =>
        Complex.exp (-(s : ℂ) * Complex.exp (Λ y))) x).sum =
    complexIndependentJet word (fun y =>
      (b : ℂ) * Complex.exp (-((b + s : ℝ) : ℂ) * Complex.exp (Λ y))) x := by
  have hphaseB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) U :=
    contDiffOn_const.mul ((contDiffOn_const.mul hΛ.cexp).cexp)
  have hphaseS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(s : ℂ) * Complex.exp (Λ y))) U :=
    (contDiffOn_const.mul hΛ.cexp).cexp
  have hmul := complexIndependentJet_mul_all_explicit word
      (fun y => (b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ y)))
      (fun y => Complex.exp (-(s : ℂ) * Complex.exp (Λ y)))
      U hU
      (smooth_jets_differentiable _ U hU hphaseB)
      (smooth_jets_differentiable _ U hU hphaseS) x hx
  rw [← hmul]
  refine congrArg (fun F => complexIndependentJet word F x) ?_
  funext y
  have hcast : (b : ℂ) + (s : ℂ) = ((b + s : ℝ) : ℂ) := by norm_cast
  calc
    ((b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) *
        Complex.exp (-(s : ℂ) * Complex.exp (Λ y))
      = (b : ℂ) * (Complex.exp (-(b : ℂ) * Complex.exp (Λ y)) *
          Complex.exp (-(s : ℂ) * Complex.exp (Λ y))) := by ring
    _ = (b : ℂ) * Complex.exp ((-(b : ℂ) * Complex.exp (Λ y)) +
          (-(s : ℂ) * Complex.exp (Λ y))) := by rw [← Complex.exp_add]
    _ = (b : ℂ) * Complex.exp (-((b : ℂ) + (s : ℂ)) * Complex.exp (Λ y)) := by
          congr 1
          congr 1
          ring
    _ = (b : ℂ) * Complex.exp (-((b + s : ℝ) : ℂ) * Complex.exp (Λ y)) := by
          rw [hcast]

/-- Word convolution is associative. -/
private theorem derivTransition_wordConvolution_assoc
    {d : ℕ}
    (A W G : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution (derivTransition_wordConvolution A W) G word =
      derivTransition_wordConvolution A (derivTransition_wordConvolution W G) word := by
  induction word generalizing A W G with
  | nil =>
      simp [derivTransition_wordConvolution, wordSplits] <;> ring
  | cons slot word ih =>
      rw [derivTransition_wordConvolution_cons, derivTransition_wordConvolution_cons]
      have hAW : (fun u => derivTransition_wordConvolution A W (slot :: u)) =
          fun u => derivTransition_wordConvolution (fun a => A (slot :: a)) W u +
            derivTransition_wordConvolution A (fun w => W (slot :: w)) u := by
        funext u
        exact derivTransition_wordConvolution_cons A W slot u
      have hWG : (fun v => derivTransition_wordConvolution W G (slot :: v)) =
          fun v => derivTransition_wordConvolution (fun w => W (slot :: w)) G v +
            derivTransition_wordConvolution W (fun g => G (slot :: g)) v := by
        funext v
        exact derivTransition_wordConvolution_cons W G slot v
      rw [hAW, derivTransition_wordConvolution_add_left, hWG,
        derivTransition_wordConvolution_add_right,
        ih (fun a => A (slot :: a)) W G,
        ih A (fun w => W (slot :: w)) G,
        ih A W (fun g => G (slot :: g))]
      ring

/-- Convolution against a phase weight and a third jet is the combined phase
convolved with that jet. The weight agrees at the point with the phase jet. -/
private theorem deriv_weighted_phase_child_convolution
    {d : ℕ} (Λ : ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U)
    (b s : ℝ) (x : ComplexSpace d) (hx : x ∈ U)
    (Wfun G : List (ComplexDerivativeSlot d) → ℂ)
    (hW : ∀ p, Wfun p =
      complexIndependentJet p (fun y =>
        Complex.exp (-(s : ℂ) * Complex.exp (Λ y))) x)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) x)
        (derivTransition_wordConvolution Wfun G) word =
      derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (b : ℂ) * Complex.exp (-((b + s : ℝ) : ℂ) * Complex.exp (Λ y))) x)
        G word := by
  let Afun : List (ComplexDerivativeSlot d) → ℂ := fun p =>
    complexIndependentJet p (fun y =>
      (b : ℂ) * Complex.exp (-(b : ℂ) * Complex.exp (Λ y))) x
  let combined : List (ComplexDerivativeSlot d) → ℂ := fun p =>
    complexIndependentJet p (fun y =>
      (b : ℂ) * Complex.exp (-((b + s : ℝ) : ℂ) * Complex.exp (Λ y))) x
  rw [← derivTransition_wordConvolution_assoc]
  have hfun : derivTransition_wordConvolution Afun Wfun = combined := by
    funext p
    have hreplace :
        derivTransition_wordConvolution Afun Wfun p =
          derivTransition_wordConvolution Afun (fun q =>
            complexIndependentJet q (fun y =>
              Complex.exp (-(s : ℂ) * Complex.exp (Λ y))) x) p := by
      simp only [derivTransition_wordConvolution]
      refine congrArg List.sum (List.map_congr_left ?_)
      intro qp _
      rw [hW qp.2]
    rw [hreplace]
    simpa [derivTransition_wordConvolution, Afun, combined] using
      deriv_phase_rate_mul Λ U hU hΛ b s x hx p
  rw [hfun]

/-- The jet of a phase-scaled symbol times a smooth factor is the Leibniz convolution
of the scaled symbol against that factor. -/
private theorem deriv_phase_symbol_product_convolution
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    (sign : Bool) (j : Fin m) (c : ℝ)
    (g : LiftedFunction Tag (n + k))
    (r : g.Representative)
    (rate : (C.logarithm sign j j).Representative)
    (f : ComplexSpace (n + k) → ℂ)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (z : ℂ) (hxU : T₀.input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (hUg : U ⊆ g.domain r)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun y =>
        ((c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y)) *
          (g.value r y)) * f y) (T₀.input z) =
      ((wordSplits word).map fun qp =>
        complexIndependentJet qp.1 (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) *
            Complex.exp ((C.logarithm sign j j).value rate y)) *
            (g.value r y)) (T₀.input z) *
          complexIndependentJet qp.2 f (T₀.input z)).sum := by
  let x := T₀.input z
  let Λ := (C.logarithm sign j j).value rate
  let phaseFn : ComplexSpace (n + k) → ℂ := fun y =>
    (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y))
  let scaled : ComplexSpace (n + k) → ℂ := fun y => phaseFn y * g.value r y
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U :=
    ((C.logarithm sign j j).smooth rate).mono hUrate
  have hphase0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Λ y))) U :=
    (contDiffOn_const.mul hΛ.cexp).cexp
  have hphase : ContDiffOn ℝ (⊤ : ℕ∞) phaseFn U :=
    contDiffOn_const.mul hphase0
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (g.value r) U := (g.smooth r).mono hUg
  have hscaled : ContDiffOn ℝ (⊤ : ℕ∞) scaled U := hphase.mul hg
  have hmul := complexIndependentJet_mul_all_explicit word scaled f U hU
    (smooth_jets_differentiable scaled U hU hscaled)
    (smooth_jets_differentiable f U hU hf) x hxU
  simpa [scaled, phaseFn, x, Λ] using hmul

set_option maxHeartbeats 2000000 in
/-- A phase times the symbol root splits into the symbol transition's remainder and
the retained symbol children. -/
private theorem deriv_scaled_symbol_jet_expand
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    {i : ι} {z : ℂ}
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (ownReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (c : ℝ)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hUg : U ⊆ ((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).domain
      (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun y =>
        (c : ℂ) * Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)) *
          (((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).value
            (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative y))
        ((A.test i).input z) =
      ((wordSplits word).map fun qp =>
        complexIndependentJet qp.1 (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) *
            Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
          ((A.test i).input z) *
          (trs.remainder i qp.2 z +
            ∑ a : trs.truncation.terms,
              ((wordSplits qp.2).map fun ab =>
                transitionWeightJet (E i) t.sign t.band a.val ab.1 z *
                  ((Ls i t.band hp).raw t.sign
                    (PacketLabel.child t.band (0 : Space t.band.val) a.val)).jet ab.2 z).sum)).sum := by
  classical
  let x := (A.test i).input z
  let Λ := (C.logarithm t.sign t.band t.band).value rate
  let phaseFn : ComplexSpace (n + k) → ℂ := fun y =>
    (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y))
  let gFn : ComplexSpace (n + k) → ℂ :=
    ((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).value
      (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U :=
    ((C.logarithm t.sign t.band t.band).smooth rate).mono hUrate
  have hphase0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-(c : ℂ) * Complex.exp (Λ y))) U :=
    (contDiffOn_const.mul hΛ.cexp).cexp
  have hphase : ContDiffOn ℝ (⊤ : ℕ∞) phaseFn U :=
    contDiffOn_const.mul hphase0
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) gFn U :=
    (((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).smooth
      (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative).mono hUg
  have hmul := complexIndependentJet_mul_all_explicit word phaseFn gFn U hU
    (smooth_jets_differentiable phaseFn U hU hphase)
    (smooth_jets_differentiable gFn U hU hg) x hxU
  have hrew :
      complexIndependentJet word (fun y => phaseFn y * gFn y) x =
        ((wordSplits word).map fun qp =>
          complexIndependentJet qp.1 phaseFn x *
            (trs.remainder i qp.2 z +
              ∑ a : trs.truncation.terms,
                ((wordSplits qp.2).map fun ab =>
                  transitionWeightJet (E i) t.sign t.band a.val ab.1 z *
                    ((Ls i t.band hp).raw t.sign
                      (PacketLabel.child t.band (0 : Space t.band.val) a.val)).jet ab.2 z).sum)).sum := by
    rw [hmul]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro qp _
    refine congrArg (fun t => complexIndependentJet qp.1 phaseFn x * t) ?_
    exact deriv_symbol_root_expansion (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ R Ls t ht hp H K trs qp.2 hz
  simpa [phaseFn, gFn, x, Λ] using hrew

set_option maxHeartbeats 2000000 in
/-- One phase-slot sum, after the band symbol is replaced by its lowered expansion. -/
private theorem deriv_tail_left_slot_symbol_expanded
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).Representative)
    (hUchild : U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).domain child)
    (hchildTag : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).tag child =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c (qp.1 ++ [slot]) z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum =
      ((wordSplits word).map fun qp =>
        ((wordSplits qp.1).map fun ab =>
          complexIndependentJet ab.1 (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z) *
            (trs.remainder i ab.2 z +
              ∑ a : trs.truncation.terms,
                ((wordSplits ab.2).map fun uv =>
                  transitionWeightJet (E i) t.sign t.band a.val uv.1 z *
                    ((Ls i t.band hp).raw t.sign
                      (PacketLabel.child t.band (0 : Space t.band.val) a.val)).jet uv.2 z).sum)).sum *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum := by
  classical
  have hslot := deriv_tail_left_slot_symbol_at (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp H K tr hc hz
    U hU hxU child hUchild hchildTag rate hUrate hrateTag word
  let r0 := deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz
  let symRaw := (σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩
  let U' := U ∩ symRaw.domain r0.representative
  have hU' : IsOpen U' := hU.inter (symRaw.domain_open r0.representative)
  have hxU' : (A.test i).input z ∈ U' := ⟨hxU, r0.contains⟩
  have hUrate' : U' ⊆ (C.logarithm t.sign t.band t.band).domain rate := by
    intro y hy
    exact hUrate hy.1
  have hUg' : U' ⊆ ((σ t.band hp).atlas.raw t.sign ⟨t.band.castSucc, 0⟩).domain
      (deriv_symbol_root_representativeAt (symbolsCover := symbolsCover) T slot σ R Ls hp t.sign hz).representative := by
    intro y hy
    simpa [symRaw, r0] using hy.2
  let childLabel := PacketLabel.child t.band t.prefixValues c
  let f := (T.atlas.raw t.sign childLabel).value child
  have hUchild' : U' ⊆ (T.atlas.raw t.sign childLabel).domain child := by
    intro y hy
    exact hUchild hy.1
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U' :=
    ((T.atlas.raw t.sign childLabel).smooth child).mono hUchild'
  have hconv := deriv_phase_symbol_product_convolution t.sign t.band c symRaw
    r0.representative rate f U' hU' hf z hxU' hUrate' hUg' word
  let u : TransitionRequest m := ⟨t.sign, t.band, t.prefixValues,
    lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
      t.sign t.band 0)⟩
  have hu : u ∈ derivTailTransitions T.atlas (symAtlas T.atlas σ) p π t := by
    unfold derivTailTransitions
    exact List.mem_cons_self
  have hchildTree := (tr.truncation.exact_terms c).mp hc |>.1
  have hcut := tr.truncation_terms c hc
  have hterms : c ∈ (sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues
      u.budget).terms :=
    ((sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues u.budget).exact_terms
      c).mpr ⟨hchildTree, hcut⟩
  have huse0 := deriv_tail_transition_childUse_mem T slot σ R ht hu hterms
  have huse : (⟨t.sign, PacketLabel.child t.band t.prefixValues c, none, t.band, .fringe⟩ :
      PacketDomainUse m) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).domainUses := by
    simpa [tailRequested] using huse0
  have hchildDom : (A.test i).input z ∈
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).domain child :=
    hUchild hxU
  rw [hslot, hconv]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro qp _
  have hjet := (deriv_eval_child_jet_eq (pointCover := tailCover) (L i) t.sign t.band t.prefixValues c z hz huse
    child hchildDom hchildTag qp.2).symm
  have hexpand := deriv_scaled_symbol_jet_expand (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ R Ls t ht hp Hs Ks trs hz c rate
    U' hU' hxU' hUrate' hUg' qp.1
  rw [hjet, hexpand]

set_option maxHeartbeats 2000000 in
/-- The expanded phase-slot sum splits into the symbol remainder and the retained
symbol children. -/
private theorem deriv_tail_left_slot_symbol_parts
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).Representative)
    (hUchild : U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).domain child)
    (hchildTag : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).tag child =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c (qp.1 ++ [slot]) z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum =
      derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => trs.remainder i v z))
        (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
        word +
      ∑ a ∈ trs.truncation.terms,
        derivTransition_wordConvolution
          (derivTransition_wordConvolution
            (fun p => complexIndependentJet p (fun y =>
              (c : ℂ) * Complex.exp (-(c : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
              ((A.test i).input z))
            (fun v => ((wordSplits v).map fun uv =>
              transitionWeightJet (E i) t.sign t.band a uv.1 z *
                ((Ls i t.band hp).raw t.sign
                  (PacketLabel.child t.band (0 : Space t.band.val) a)).jet uv.2 z).sum))
          (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
          word := by
  classical
  have hexp := deriv_tail_left_slot_symbol_expanded (tailCover := tailCover) (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ R L Ls ht hp H K tr hc hz
    U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs word
  refine hexp.trans ?_
  let x := (A.test i).input z
  let Afun : List (ComplexDerivativeSlot (n + k)) → ℂ := fun p =>
    complexIndependentJet p (fun y =>
      (c : ℂ) * Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm t.sign t.band t.band).value rate y))) x
  let Rfun : List (ComplexDerivativeSlot (n + k)) → ℂ := fun v => trs.remainder i v z
  let Ffun : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ := fun a v =>
    ((wordSplits v).map fun uv =>
      transitionWeightJet (E i) t.sign t.band a uv.1 z *
        ((Ls i t.band hp).raw t.sign
          (PacketLabel.child t.band (0 : Space t.band.val) a)).jet uv.2 z).sum
  let Bfun : List (ComplexDerivativeSlot (n + k)) → ℂ := fun w =>
    ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z
  have hcoe :
      (fun v => Rfun v + ∑ a : trs.truncation.terms, Ffun a.val v) =
        fun v => Rfun v + ∑ a ∈ trs.truncation.terms, Ffun a v := by
    funext v
    congr 1
    simpa using (Finset.sum_coe_sort (s := trs.truncation.terms) (f := fun a => Ffun a v))
  change derivTransition_wordConvolution
      (fun u => derivTransition_wordConvolution Afun
        (fun v => Rfun v + ∑ a : trs.truncation.terms, Ffun a.val v) u) Bfun word =
    derivTransition_wordConvolution (derivTransition_wordConvolution Afun Rfun) Bfun word +
      ∑ a ∈ trs.truncation.terms,
        derivTransition_wordConvolution (derivTransition_wordConvolution Afun (Ffun a)) Bfun word
  rw [hcoe, derivTransition_wordConvolution_split_sum]

/-- One symbol child, after its phase weight is absorbed into the tail phase.
The coefficient is the tail exponent, and the resulting phase has the summed rate. -/
private theorem deriv_symbol_child_combined_phase
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {i : ι} {z : ℂ}
    (sign : Bool) (j : Fin m) (c s : ℝ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrateTag : (C.logarithm sign j j).tag rate = (E i).lift sign j)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (G B : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) :
    derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm sign j j).value rate y)))
            ((A.test i).input z))
          (fun v => ((wordSplits v).map fun uv =>
            transitionWeightJet (E i) sign j s uv.1 z * G uv.2).sum))
        B word =
      derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) *
              Complex.exp ((C.logarithm sign j j).value rate y)))
            ((A.test i).input z))
          G)
        B word := by
  let x := (A.test i).input z
  let Λ := (C.logarithm sign j j).value rate
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U :=
    ((C.logarithm sign j j).smooth rate).mono hUrate
  have hrate : x ∈ (C.logarithm sign j j).domain rate := hUrate hxU
  have hW : ∀ p, transitionWeightJet (E i) sign j s p z =
      complexIndependentJet p (fun y =>
        Complex.exp (-(s : ℂ) * Complex.exp (Λ y))) x :=
    fun p => deriv_transitionWeightJet_eq_rateRepresentative sign j s z hz rate hrate
      hrateTag p
  have hstep : ∀ w,
      derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y))) x)
        (derivTransition_wordConvolution
          (fun p => transitionWeightJet (E i) sign j s p z) G) w =
      derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x)
        G w :=
    fun w => deriv_weighted_phase_child_convolution Λ U hU hΛ c s x hxU
      (fun p => transitionWeightJet (E i) sign j s p z) G hW w
  have hinner :
      (fun v => ((wordSplits v).map fun uv =>
        transitionWeightJet (E i) sign j s uv.1 z * G uv.2).sum) =
      derivTransition_wordConvolution (fun p => transitionWeightJet (E i) sign j s p z) G := rfl
  have hfun :
      derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) * Complex.exp (Λ y))) x)
        (fun v => ((wordSplits v).map fun uv =>
          transitionWeightJet (E i) sign j s uv.1 z * G uv.2).sum) =
      derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x)
        G := by
    rw [hinner]
    funext w
    exact hstep w
  simpa [x, Λ] using congrArg (fun f => derivTransition_wordConvolution f B word) hfun

/-- Leibniz convolution is commutative in its two factors. -/
private theorem derivTransition_wordConvolution_comm {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution f g word =
      derivTransition_wordConvolution g f word := by
  induction word generalizing f g with
  | nil => simp [derivTransition_wordConvolution, wordSplits]; ring
  | cons slot word ih =>
      rw [derivTransition_wordConvolution_cons, derivTransition_wordConvolution_cons,
        ih (fun a => f (slot :: a)) g, ih f (fun b => g (slot :: b))]
      ring

/-- A constant multiplier slides from the left factor of a Leibniz convolution
to the right factor. -/
private theorem derivTransition_wordConvolution_const_slide {d : ℕ}
    (c : ℂ) (f g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution (fun w => c * f w) g word =
      derivTransition_wordConvolution f (fun w => c * g w) word := by
  unfold derivTransition_wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons]
      dsimp at ih
      rw [ih]
      ring

/-- A constant on the second factor factors out of the convolution. -/
private theorem derivTransition_wordConvolution_const_factor {d : ℕ}
    (c : ℂ) (f g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution f (fun w => c * g w) word =
      c * derivTransition_wordConvolution f g word := by
  unfold derivTransition_wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons]
      dsimp at ih
      rw [ih]
      ring

/-- Move a constant off the first factor and swap the last two factors.
The resulting outer factor is the unscaled first function. -/
private theorem derivTransition_wordConvolution_phase_reorder {d : ℕ}
    (c : ℂ) (A P G B : List (ComplexDerivativeSlot d) → ℂ)
    (hA : ∀ w, A w = c * P w)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution (derivTransition_wordConvolution A G) B word =
      derivTransition_wordConvolution P
        (derivTransition_wordConvolution (fun w => c * B w) G) word := by
  have hAG : derivTransition_wordConvolution A G =
      derivTransition_wordConvolution (fun w => c * P w) G := by
    funext w
    simp only [derivTransition_wordConvolution]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro uv _
    rw [hA uv.1]
  have hcomm : derivTransition_wordConvolution G B =
      derivTransition_wordConvolution B G := by
    funext v
    exact derivTransition_wordConvolution_comm G B v
  have hslide : derivTransition_wordConvolution (fun w => c * P w) B =
      derivTransition_wordConvolution P (fun w => c * B w) := by
    funext v
    exact derivTransition_wordConvolution_const_slide c P B v
  rw [hAG, derivTransition_wordConvolution_assoc, hcomm,
    ← derivTransition_wordConvolution_assoc, hslide,
    derivTransition_wordConvolution_assoc]

/-- The constant in front of a phase factors out of every jet. -/
private theorem deriv_scaled_phase_jet_factor
    {d : ℕ} (Λ : ComplexSpace d → ℂ) (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U)
    (c rate : ℝ) (x : ComplexSpace d) (hx : x ∈ U)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun y =>
      (c : ℂ) * Complex.exp (-((rate : ℝ) : ℂ) * Complex.exp (Λ y))) x =
    (c : ℂ) * complexIndependentJet word (fun y =>
      Complex.exp (-((rate : ℝ) : ℂ) * Complex.exp (Λ y))) x := by
  have hphase : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (-((rate : ℝ) : ℂ) * Complex.exp (Λ y))) U :=
    (contDiffOn_const.mul hΛ.cexp).cexp
  have hscaled : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (c : ℂ) * Complex.exp (-((rate : ℝ) : ℂ) * Complex.exp (Λ y))) U :=
    contDiffOn_const.mul hphase
  exact complexIndependentJet_const_mul word (c : ℂ)
    (fun y => Complex.exp (-((rate : ℝ) : ℂ) * Complex.exp (Λ y))) U hU
    (smooth_jets_differentiable _ U hU hscaled)
    (smooth_jets_differentiable _ U hU hphase) x hx

/-- One symbol child at the summed rate is the output phase times the band Leibniz term.
The constant is the tail exponent, and it multiplies the tail child. -/
private theorem deriv_symbol_child_band_pair
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {i : ι} {z : ℂ}
    (sign : Bool) (j : Fin m) (c s : ℝ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrateTag : (C.logarithm sign j j).tag rate = (E i).lift sign j)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (G B : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) :
    derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) *
              Complex.exp ((C.logarithm sign j j).value rate y)))
            ((A.test i).input z))
          G)
        B word =
      derivTransition_wordConvolution
        (fun p => transitionWeightJet (E i) sign j (c + s) p z)
        (derivTransition_wordConvolution (fun w => (c : ℂ) * B w) G)
        word := by
  let x := (A.test i).input z
  let Λ := (C.logarithm sign j j).value rate
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U :=
    ((C.logarithm sign j j).smooth rate).mono hUrate
  have hrate : x ∈ (C.logarithm sign j j).domain rate := hUrate hxU
  have hP : ∀ w, transitionWeightJet (E i) sign j (c + s) w z =
      complexIndependentJet w (fun y =>
        Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x := by
    intro w
    simpa [Λ, x] using deriv_transitionWeightJet_eq_rateRepresentative sign j (c + s) z hz
      rate hrate hrateTag w
  have hfactor : ∀ w,
      complexIndependentJet w (fun y =>
        (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x =
      (c : ℂ) * complexIndependentJet w (fun y =>
        Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x :=
    fun w => deriv_scaled_phase_jet_factor Λ U hU hΛ c (c + s) x hxU w
  have hA : ∀ w,
      complexIndependentJet w (fun y =>
        (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x =
      (c : ℂ) * transitionWeightJet (E i) sign j (c + s) w z := by
    intro w
    rw [hfactor w, ← hP w]
  have hre := derivTransition_wordConvolution_phase_reorder (c : ℂ)
    (fun p => complexIndependentJet p (fun y =>
      (c : ℂ) * Complex.exp (-((c + s : ℝ) : ℂ) * Complex.exp (Λ y))) x)
    (fun p => transitionWeightJet (E i) sign j (c + s) p z)
    G B hA word
  simpa [x, Λ] using hre

/-- A live fiber pair is the Leibniz convolution of the scaled tail jet and the symbol jet.
The scale is the left vector's coordinate at the band. -/
private theorem deriv_pair_leibniz_convolution
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {q : Fin m} (hq : p ≤ q) (hql : q.val < d.val)
    (left right : Space d.val) (c : ℝ)
    (hcoord : left ⟨q.val, hql⟩ = c)
    (hboth : UnderPrefix p π ⟨d, left⟩ ∧ UnderPrefix q 0 ⟨d, right⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql left right word z =
      derivTransition_wordConvolution
        (fun w => (c : ℂ) * (L.raw sign ⟨d, left⟩).jet w z)
        (fun w => ((Ls q hq).raw sign ⟨d, right⟩).jet w z)
        word := by
  classical
  unfold dPairLeibnizAt
  rw [if_pos hboth]
  unfold derivTransition_wordConvolution
  refine congrArg List.sum (List.map_congr_left ?_)
  intro uv _
  rw [hcoord]

set_option maxHeartbeats 2000000 in
/-- The mixed jet at one band is the sum of its fiber pairs, after convolution. -/
private theorem deriv_band_jet_convolution_sum
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (q : Fin m)
    (hq : p ≤ q) (hql : q.val < d.val)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => dBandJetAt T slot σ L Ls sign d μ q v z) word =
      ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign d μ)),
        derivTransition_wordConvolution weight
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            idx.val.1 idx.val.2 v z) word := by
  classical
  let Index := RawProductIndex (weightFamily T.atlas p π q)
    (prefixFamily (symAtlas T.atlas σ q) q 0) sign d μ
  have hjet : ∀ v, dBandJetAt T slot σ L Ls sign d μ q v z =
      ∑ idx ∈ (Finset.univ : Finset Index),
        dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 v z := by
    intro v
    unfold dBandJetAt
    rw [dif_pos hq, dif_pos hql]
  have hfun :
      (fun v => dBandJetAt T slot σ L Ls sign d μ q v z) =
        fun v => ∑ idx ∈ (Finset.univ : Finset Index),
          dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            idx.val.1 idx.val.2 v z := by
    funext v
    exact hjet v
  rw [hfun]
  simpa [Index] using
    derivTransition_wordConvolution_finset_sum (Finset.univ : Finset Index) weight
      (fun (idx : Index) v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
        idx.val.1 idx.val.2 v z) word

/-- The self-band fiber whose last coordinates are the tail and symbol exponents.
The left coordinate at this band is the tail exponent. -/
private theorem deriv_self_band_snoc_convolution
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (prefixValues : Space j.val) (b s0 : ℝ)
    (hql : j.val < (nextLevel j).val)
    (hleft : UnderPrefix p π ⟨nextLevel j, Fin.snoc prefixValues b⟩)
    (hright : UnderPrefix j 0 ⟨nextLevel j, Fin.snoc (0 : Space j.val) s0⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
        (Fin.snoc prefixValues b) (Fin.snoc (0 : Space j.val) s0) word z =
      derivTransition_wordConvolution
        (fun w => (b : ℂ) *
          (L.raw sign ⟨nextLevel j, Fin.snoc prefixValues b⟩).jet w z)
        (fun w =>
          ((Ls j hp).raw sign ⟨nextLevel j, Fin.snoc (0 : Space j.val) s0⟩).jet w z)
        word := by
  have hcoord : (Fin.snoc prefixValues b : Space (nextLevel j).val) ⟨j.val, hql⟩ = b := by
    have hEq : (nextLevel j).val = j.val + 1 := rfl
    have hbase : (Fin.snoc prefixValues b : Space (j.val + 1)) ⟨j.val, hEq ▸ hql⟩ = b := by
      have hidx : (⟨j.val, hEq ▸ hql⟩ : Fin (j.val + 1)) = Fin.last j.val :=
        Fin.ext (Fin.val_last j.val).symm
      rw [hidx, Fin.snoc_last]
    exact hbase
  exact deriv_pair_leibniz_convolution T slot σ L Ls hp hql
    (Fin.snoc prefixValues b) (Fin.snoc (0 : Space j.val) s0) b hcoord ⟨hleft, hright⟩ word z

/-- One earlier band of a snoc pair is the parent coordinate times the pair jet.
`Fin.snoc` keeps every coordinate before the last. -/
private theorem deriv_snoc_earlier_pair_convolution
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j q : Fin m) (hq : p ≤ q)
    (hqj : q.val < j.val) (hql : q.val < (nextLevel j).val)
    (α β : Space j.val) (exL exR : ℝ)
    (hleft : UnderPrefix p π ⟨nextLevel j, Fin.snoc α exL⟩)
    (hright : UnderPrefix q 0 ⟨nextLevel j, Fin.snoc β exR⟩)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
          (Fin.snoc α exL) (Fin.snoc β exR) v z) word =
      ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
        derivTransition_wordConvolution weight
          (derivTransition_wordConvolution
            (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
            (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z))
          word := by
  have hcoord : (Fin.snoc α exL : Space (nextLevel j).val) ⟨q.val, hql⟩ =
      α ⟨q.val, hqj⟩ := by
    have hEq : (nextLevel j).val = j.val + 1 := rfl
    have hbase : (Fin.snoc α exL : Space (j.val + 1)) ⟨q.val, hEq ▸ hql⟩ =
        α ⟨q.val, hqj⟩ := by
      have hidx : (⟨q.val, hEq ▸ hql⟩ : Fin (j.val + 1)) =
          Fin.castSucc ⟨q.val, hqj⟩ := Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]
    exact hbase
  have hpair : ∀ v,
      dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
          (Fin.snoc α exL) (Fin.snoc β exR) v z =
        derivTransition_wordConvolution
          (fun w => ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
          (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v :=
    fun v => deriv_pair_leibniz_convolution T slot σ L Ls hq hql
      (Fin.snoc α exL) (Fin.snoc β exR) (α ⟨q.val, hqj⟩) hcoord ⟨hleft, hright⟩ v z
  have hfun :
      (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
          (Fin.snoc α exL) (Fin.snoc β exR) v z) =
        fun v => derivTransition_wordConvolution
          (fun w => ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
          (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v := by
    funext v
    exact hpair v
  rw [hfun]
  have hslide :
      (fun v => derivTransition_wordConvolution
          (fun w => ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
          (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v) =
        fun v => derivTransition_wordConvolution
          (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
          (fun w => ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v := by
    funext v
    exact derivTransition_wordConvolution_const_slide ((α ⟨q.val, hqj⟩ : ℝ) : ℂ)
      (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
      (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v
  rw [hslide]
  have hinner :
      (fun v => derivTransition_wordConvolution
          (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
          (fun w => ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v) =
        fun v => ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          derivTransition_wordConvolution
            (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
            (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v := by
    funext v
    exact derivTransition_wordConvolution_const_factor ((α ⟨q.val, hqj⟩ : ℝ) : ℂ)
      (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
      (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z) v
  rw [hinner]
  exact derivTransition_wordConvolution_const_factor ((α ⟨q.val, hqj⟩ : ℝ) : ℂ) weight
    (derivTransition_wordConvolution
      (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc α exL⟩).jet w z)
      (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc β exR⟩).jet w z))
    word

set_option maxHeartbeats 2000000 in
/-- One earlier band of a child label is the sum of its live snoc pairs.
A dead fiber contributes nothing. A live fiber contributes the parent coordinate
times the pair jet. -/
private theorem deriv_snoc_earlier_band_fiber_sum
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j q : Fin m) (hq : p ≤ q)
    (hqj : q.val < j.val) (hql : q.val < (nextLevel j).val)
    (α : Space j.val) (e : ℝ)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z)
        word =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign (nextLevel j) (Fin.snoc α e),
        if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
          ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution weight
              (derivTransition_wordConvolution
                (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                (fun w => ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
              word
        else 0 := by
  classical
  have hsum := deriv_band_jet_convolution_sum T slot σ L Ls sign (nextLevel j)
    (Fin.snoc α e) q hq hql weight word z
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
      UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩
  · rw [dif_pos hboth]
    have hL : u.val.1 =
        Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val)) :=
      (Fin.snoc_init_self u.val.1).symm
    have hR : u.val.2 =
        Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val)) :=
      (Fin.snoc_init_self u.val.2).symm
    have hfun :
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            u.val.1 u.val.2 v z) =
          fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val)))
            (Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val))) v z := by
      funext v
      exact (congrArg
          (fun l => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            l u.val.2 v z) hL).trans
        (congrArg
          (fun r => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            (Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val))) r v z) hR)
    rw [hfun]
    have hleft : UnderPrefix p π ⟨nextLevel j,
        Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val))⟩ := hL ▸ hboth.1
    have hright : UnderPrefix q 0 ⟨nextLevel j,
        Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val))⟩ := hR ▸ hboth.2
    have hpair := deriv_snoc_earlier_pair_convolution T slot σ L Ls (sign := sign)
      j q hq hqj hql (Fin.init u.val.1) (Fin.init u.val.2)
      (u.val.1 (Fin.last j.val)) (u.val.2 (Fin.last j.val))
      hleft hright weight word z
    rw [hpair]
    have hfunL :
        (fun w => (L.raw sign ⟨nextLevel j,
            Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last j.val))⟩).jet w z) =
          fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z := by
      funext w
      exact congrArg (fun v => (L.raw sign ⟨nextLevel j, v⟩).jet w z) hL.symm
    have hfunR :
        (fun w => ((Ls q hq).raw sign ⟨nextLevel j,
            Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val))⟩).jet w z) =
          fun w => ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z := by
      funext w
      exact congrArg (fun v => ((Ls q hq).raw sign ⟨nextLevel j, v⟩).jet w z) hR.symm
    have hinner :=
      (congrArg (fun f =>
          derivTransition_wordConvolution f
            (fun w => ((Ls q hq).raw sign ⟨nextLevel j,
              Fin.snoc (Fin.init u.val.2) (u.val.2 (Fin.last j.val))⟩).jet w z))
        hfunL).trans
      (congrArg (fun g =>
          derivTransition_wordConvolution
            (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z) g) hfunR)
    exact congrArg
      (fun t => ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
        derivTransition_wordConvolution weight t word) hinner
  · rw [dif_neg hboth]
    have hzero : ∀ v,
        dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
          u.val.1 u.val.2 v z = 0 := by
      intro v
      unfold dPairLeibnizAt
      rw [if_neg hboth]
    have hfun :
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hq hql
            u.val.1 u.val.2 v z) = fun _ => 0 := by
      funext v
      exact hzero v
    rw [hfun]
    unfold derivTransition_wordConvolution
    generalize hSplits : wordSplits word = splits
    clear hSplits
    induction splits with
    | nil => simp
    | cons uv tail ih =>
        simp only [List.map_cons, List.sum_cons]
        have hhead : weight uv.1 * (fun _ => (0 : ℂ)) uv.2 = 0 := by
          dsimp
          rw [mul_zero]
        rw [hhead, zero_add]
        exact ih

set_option maxHeartbeats 2000000 in
/-- One symbol child at the self band is the output phase convolved with that fiber.
The fiber's left coordinate is the tail exponent, and the phase has the summed rate. -/
private theorem deriv_symbol_child_self_band_fiber
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : ∀ i, TailEvalOn S₁ T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas (E i))
    {i : ι} {z : ℂ}
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (prefixValues : Space j.val) (c s : ℝ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrateTag : (C.logarithm sign j j).tag rate = (E i).lift sign j)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (hql : j.val < (nextLevel j).val)
    (hleft : UnderPrefix p π ⟨nextLevel j, Fin.snoc prefixValues c⟩)
    (hright : UnderPrefix j 0 ⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩)
    (word : List (ComplexDerivativeSlot (n + k))) :
    derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun r => complexIndependentJet r (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm sign j j).value rate y)))
            ((A.test i).input z))
          (fun v => ((wordSplits v).map fun uv =>
            transitionWeightJet (E i) sign j s uv.1 z *
              ((Ls i j hp).raw sign
                (PacketLabel.child j (0 : Space j.val) s)).jet uv.2 z).sum))
        (fun w => ((L i).raw sign (PacketLabel.child j prefixValues c)).jet w z)
        word =
      derivTransition_wordConvolution
        (fun r => transitionWeightJet (E i) sign j (c + s) r z)
        (fun v => dPairLeibnizAt T slot σ (sign := sign) (L i) (fun q h => Ls i q h)
          hp hql (Fin.snoc prefixValues c) (Fin.snoc (0 : Space j.val) s) v z)
        word := by
  classical
  let G : List (ComplexDerivativeSlot (n + k)) → ℂ := fun w =>
    ((Ls i j hp).raw sign (PacketLabel.child j (0 : Space j.val) s)).jet w z
  let B : List (ComplexDerivativeSlot (n + k)) → ℂ := fun w =>
    ((L i).raw sign (PacketLabel.child j prefixValues c)).jet w z
  have hphase := deriv_symbol_child_combined_phase sign j c s hz rate hrateTag
    U hU hxU hUrate G B word
  have hband := deriv_symbol_child_band_pair sign j c s hz rate hrateTag
    U hU hxU hUrate G B word
  have hlabL : PacketLabel.child j prefixValues c =
      (⟨nextLevel j, Fin.snoc prefixValues c⟩ : PacketLabel m) :=
    Sigma.ext rfl (heq_of_eq rfl)
  have hlabS : PacketLabel.child j (0 : Space j.val) s =
      (⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩ : PacketLabel m) :=
    Sigma.ext rfl (heq_of_eq rfl)
  have hfun :
      derivTransition_wordConvolution (fun w => (c : ℂ) * B w) G =
        fun v => dPairLeibnizAt T slot σ (sign := sign) (L i) (fun q h => Ls i q h)
          hp hql (Fin.snoc prefixValues c) (Fin.snoc (0 : Space j.val) s) v z := by
    funext v
    have hsnoc := deriv_self_band_snoc_convolution T slot σ (L i) (fun q h => Ls i q h)
      (sign := sign) j hp prefixValues c s hql hleft hright v z
    rw [← hlabL, ← hlabS] at hsnoc
    simpa [B, G] using hsnoc.symm
  have hrew := congrArg
    (fun f => derivTransition_wordConvolution
      (fun r => transitionWeightJet (E i) sign j (c + s) r z) f word) hfun
  simpa [G, B] using hphase.trans (hband.trans hrew)

/-- A child of a prefix-tail transition lies under that prefix. -/
private theorem deriv_underPrefix_output_child
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (a : ℝ) :
    UnderPrefix p π ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ := by
  have hlab : PacketLabel.child t.band t.prefixValues a =
      (⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩ : PacketLabel m) :=
    Sigma.ext rfl (heq_of_eq rfl)
  have hchild : UnderPrefix p π (PacketLabel.child t.band t.prefixValues a) := by
    obtain ⟨hband, hpref⟩ := hR.2 t ht
    refine ⟨Nat.le_succ_of_le hband, fun j => ?_⟩
    have hj : j.val < t.band.val := lt_of_lt_of_le j.isLt hband
    have hcast : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hband)⟩ :
        Fin (t.band.val + 1)) =
        (⟨j.val, hj⟩ : Fin t.band.val).castSucc := rfl
    change (PacketLabel.child t.band t.prefixValues a).2
      ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hband)⟩ = π j
    unfold PacketLabel.child
    dsimp only
    rw [hcast, Fin.snoc_castSucc]
    exact hpref ⟨j.val, hj⟩ j.isLt
  exact hlab ▸ hchild

/-- The zero-prefix symbol child lies under the zero prefix of its band. -/
private theorem deriv_underPrefix_zero_symbol_child (j : Fin m) (s : ℝ) :
    UnderPrefix j 0 ⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩ := by
  have hlab : PacketLabel.child j (0 : Space j.val) s =
      (⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩ : PacketLabel m) :=
    Sigma.ext rfl (heq_of_eq rfl)
  have hchild : UnderPrefix j 0 (PacketLabel.child j (0 : Space j.val) s) := by
    refine ⟨Nat.le_succ j.val, fun l => ?_⟩
    change (PacketLabel.child j (0 : Space j.val) s).2
      ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_succ j.val)⟩ = (0 : Space j.val) l
    unfold PacketLabel.child
    dsimp only
    have hidx : (⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_succ j.val)⟩ : Fin (j.val + 1)) =
        Fin.castSucc l := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc]
  exact hlab ▸ hchild

/-- One symbol child of a prefix-tail transition is the output phase at the summed
rate, convolved with the self-band fiber of those two exponents. -/
private theorem deriv_transition_symbol_child_fiber
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : ∀ i, TailEvalOn S₁ T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (c s : ℝ) {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).domain)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hql : t.band.val < (nextLevel t.band).val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun r => complexIndependentJet r (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => ((wordSplits v).map fun uv =>
            transitionWeightJet (E i) t.sign t.band s uv.1 z *
              ((Ls i t.band hp).raw t.sign
                (PacketLabel.child t.band (0 : Space t.band.val) s)).jet uv.2 z).sum))
        (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
        word =
      derivTransition_wordConvolution
        (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
        (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
          hp hql (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z)
        word :=
  deriv_symbol_child_self_band_fiber T slot σ L Ls (sign := t.sign) t.band hp
    t.prefixValues c s hz rate hrateTag U hU hxU hUrate hql
    (deriv_underPrefix_output_child hR ht c)
    (deriv_underPrefix_zero_symbol_child t.band s) word

/-- The retained symbol children of one tail exponent, each replaced by its self-band fiber. -/
private theorem deriv_transition_symbol_child_fiber_sum
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : ∀ i, TailEvalOn S₁ T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (c : ℝ) (symTerms : Finset ℝ) {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).domain)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hql : t.band.val < (nextLevel t.band).val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∑ s ∈ symTerms,
        derivTransition_wordConvolution
          (derivTransition_wordConvolution
            (fun r => complexIndependentJet r (fun y =>
              (c : ℂ) * Complex.exp (-(c : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
              ((A.test i).input z))
            (fun v => ((wordSplits v).map fun uv =>
              transitionWeightJet (E i) t.sign t.band s uv.1 z *
                ((Ls i t.band hp).raw t.sign
                  (PacketLabel.child t.band (0 : Space t.band.val) s)).jet uv.2 z).sum))
          (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
          word =
      ∑ s ∈ symTerms,
        derivTransition_wordConvolution
          (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
          (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
            hp hql (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z)
          word := by
  classical
  refine Finset.sum_congr rfl ?_
  intro s _
  exact deriv_transition_symbol_child_fiber T slot σ hR L Ls ht hp c s hz rate
    hrateTag U hU hxU hUrate hql word

/-- One retained tail child: the phase-slot sum is the symbol remainder plus the self-band fibers. -/
private theorem deriv_tail_left_slot_symbol_fibers
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {c : ℝ} (hc : c ∈ tr.truncation.terms)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).Representative)
    (hUchild : U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).domain child)
    (hchildTag : (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues c)).tag child =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band c (qp.1 ++ [slot]) z *
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum =
      derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => trs.remainder i v z))
        (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
        word +
      ∑ s ∈ trs.truncation.terms,
        derivTransition_wordConvolution
          (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
          (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
            hp hql (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z)
          word := by
  classical
  have hparts := deriv_tail_left_slot_symbol_parts (tailCover := tailCover) (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ R L Ls ht hp H K tr hc hz
    U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs word
  have hfiber := deriv_transition_symbol_child_fiber_sum T slot σ hR L Ls ht hp c
    trs.truncation.terms hz.1 rate hrateTag U hU hxU hUrate hql word
  exact hparts.trans (congrArg (fun s =>
    derivTransition_wordConvolution
      (derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) *
            Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
          ((A.test i).input z))
        (fun v => trs.remainder i v z))
      (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
      word + s) hfiber)

/-- Every retained tail child: the phase-slot sum is the symbol remainder plus the self-band fibers. -/
private theorem deriv_tail_left_slot_symbol_fiber_family
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∑ a : tr.truncation.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
            ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum =
      ∑ a : tr.truncation.terms,
        (derivTransition_wordConvolution
          (derivTransition_wordConvolution
            (fun p => complexIndependentJet p (fun y =>
              (a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
              ((A.test i).input z))
            (fun v => trs.remainder i v z))
          (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet w z)
          word +
        ∑ s ∈ trs.truncation.terms,
          derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band (a.val + s) r z)
            (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
              hp hql
              (Fin.snoc t.prefixValues a.val) (Fin.snoc (0 : Space t.band.val) s) v z)
            word) := by
  classical
  refine Finset.sum_congr rfl ?_
  intro a _
  exact deriv_tail_left_slot_symbol_fibers (tailCover := tailCover) (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ hR L Ls ht hp H K tr a.property hz
    U hU hxU (child a) (hUchild a) (hchildTag a) rate hUrate hrateTag Hs Ks trs hql word

/-- The retained phase-slot sum splits into symbol remainders and self-band fibers. -/
private theorem deriv_tail_left_slot_symbol_fiber_split
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∑ a : tr.truncation.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
            ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum =
      (∑ a : tr.truncation.terms,
        derivTransition_wordConvolution
          (derivTransition_wordConvolution
            (fun p => complexIndependentJet p (fun y =>
              (a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
              ((A.test i).input z))
            (fun v => trs.remainder i v z))
          (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet w z)
          word) +
      ∑ a : tr.truncation.terms,
        ∑ s ∈ trs.truncation.terms,
          derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band (a.val + s) r z)
            (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
              hp hql
              (Fin.snoc t.prefixValues a.val) (Fin.snoc (0 : Space t.band.val) s) v z)
            word := by
  classical
  refine (deriv_tail_left_slot_symbol_fiber_family (tailCover := tailCover) (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ hR L Ls ht hp H K tr hz
    U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs hql word).trans ?_
  exact Finset.sum_add_distrib

/-- The self-band pair of a tail exponent and a symbol exponent is one raw product fiber
of the output child at their sum, once the parent prefixes collide and both exponents are children. -/
private theorem deriv_self_band_fiber_mem
    (sign : Bool) (j : Fin m) (α : Space j.val) (c s : ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (hc : c ∈ T.atlas.tree.children sign j α)
    (hs : s ∈ (symAtlas T.atlas σ j).tree.children sign j 0) :
    (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) ∈
      rawProductFiberFinset (weightFamily T.atlas p π j)
        (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
        (Fin.snoc α (c + s)) := by
  classical
  let hd : j.val + 1 ≤ m := Nat.succ_le_of_lt j.isLt
  have hmem : (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign hd
        (Fin.snoc α (c + s)) :=
    (deriv_rawPrefixProductFiber_snoc_iff_local T.atlas.tree
      (symAtlas T.atlas σ j).tree sign j α (c + s) hd α 0 c s).mpr
      ⟨hparent, hc, hs, rfl⟩
  unfold rawProductFiberFinset
  change (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) ∈
    (finite_rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign hd
      (Fin.snoc α (c + s))).toFinset
  exact (finite_rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign hd
    (Fin.snoc α (c + s))).mem_toFinset.mpr hmem

section

local instance {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val} :
    DecidableEq (RawProductIndex A B sign d μ) := Classical.decEq _

set_option maxHeartbeats 2000000 in
/-- The mixed jet at an output child, after convolution, splits off the self-band fiber.
The other raw-product indices stay in the remaining sum. -/
private theorem deriv_self_band_jet_erase
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (α : Space j.val) (c s : ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (hc : c ∈ T.atlas.tree.children sign j α)
    (hs : s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hql : j.val < (nextLevel j).val)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j)
          (Fin.snoc α (c + s)) j v z) word =
      derivTransition_wordConvolution weight
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word +
      ∑ idx ∈ ((Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
          (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
          (Fin.snoc α (c + s)))).erase
          ⟨(Fin.snoc α c, Fin.snoc (0 : Space j.val) s),
            deriv_self_band_fiber_mem T slot σ sign j α c s hparent hc hs⟩),
        derivTransition_wordConvolution weight
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word := by
  classical
  rw [deriv_band_jet_convolution_sum T slot σ L Ls sign (nextLevel j)
    (Fin.snoc α (c + s)) j hp hql weight word z]
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_univ ⟨(Fin.snoc α c, Fin.snoc (0 : Space j.val) s),
      deriv_self_band_fiber_mem T slot σ sign j α c s hparent hc hs⟩)]

set_option maxHeartbeats 2000000 in
/-- The retained tail-and-symbol pairs that sum to one output exponent, as raw-product indices
of that output child. -/
private def derivSelfBandIndexSet {sign : Bool} (j : Fin m) (α : Space j.val) (e : ℝ)
    (tailTerms symTerms : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0) :
    Finset (RawProductIndex (weightFamily T.atlas p π j)
      (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j) (Fin.snoc α e)) := by
  classical
  let Index := RawProductIndex (weightFamily T.atlas p π j)
    (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j) (Fin.snoc α e)
  let pairs := (tailTerms.product symTerms).filter fun p => p.1 + p.2 = e
  exact pairs.attach.image fun p =>
    (⟨(Fin.snoc α p.val.1, Fin.snoc (0 : Space j.val) p.val.2), by
      have hp := Finset.mem_filter.mp p.property
      have hc := htail p.val.1 (Finset.mem_product.mp hp.1).1
      have hs := hsym p.val.2 (Finset.mem_product.mp hp.1).2
      have hmem := deriv_self_band_fiber_mem T slot σ sign j α p.val.1 p.val.2
        hparent hc hs
      exact hp.2 ▸ hmem⟩ : Index)

set_option maxHeartbeats 2000000 in
/-- At one output exponent the mixed jet splits into the retained self-band pairs and the rest. -/
private theorem deriv_self_band_exponent_split
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (α : Space j.val) (tailTerms symTerms : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (e : ℝ) (hql : j.val < (nextLevel j).val)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z) word =
      ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms hparent htail hsym,
        derivTransition_wordConvolution weight
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word +
      ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
          (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
          (Fin.snoc α e))) \
        derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms hparent htail hsym,
        derivTransition_wordConvolution weight
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word := by
  classical
  rw [deriv_band_jet_convolution_sum T slot σ L Ls sign (nextLevel j)
    (Fin.snoc α e) j hp hql weight word z]
  rw [← Finset.sum_sdiff (s₁ := derivSelfBandIndexSet T slot σ (sign := sign) j α e
      tailTerms symTerms hparent htail hsym) (s₂ := Finset.univ) (Finset.subset_univ _)]
  rw [add_comm]

set_option maxHeartbeats 2000000 in
/-- A self-band index is a retained tail exponent and a retained symbol exponent that sum to the
output exponent. -/
private theorem deriv_self_band_index_pair_mem
    {sign : Bool} (j : Fin m) (α : Space j.val) (e : ℝ)
    (tailTerms symTerms : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (idx : RawProductIndex (weightFamily T.atlas p π j)
      (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j) (Fin.snoc α e)) :
    idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
        hparent htail hsym ↔
      ∃ c ∈ tailTerms, ∃ s ∈ symTerms, c + s = e ∧
        idx.val = (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) := by
  classical
  constructor
  · intro hmem
    unfold derivSelfBandIndexSet at hmem
    dsimp only at hmem
    obtain ⟨p, hp, hfeq⟩ := Finset.mem_image.mp hmem
    have hf := Finset.mem_filter.mp p.property
    exact ⟨p.val.1, (Finset.mem_product.mp hf.1).1, p.val.2,
      (Finset.mem_product.mp hf.1).2, hf.2, (congrArg Subtype.val hfeq).symm⟩
  · rintro ⟨c, hc, s, hs, hsum, hval⟩
    unfold derivSelfBandIndexSet
    dsimp only
    refine Finset.mem_image.mpr ?_
    have hp : (c, s) ∈ (tailTerms.product symTerms).filter (fun q => q.1 + q.2 = e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hs⟩, hsum⟩
    refine ⟨⟨(c, s), hp⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    exact hval.symm

set_option maxHeartbeats 2000000 in
/-- Summing a value over the self-band indices is the same as summing it over the retained pairs. -/
private theorem deriv_self_band_retained_pair_sum
    {sign : Bool} (j : Fin m) (α : Space j.val) (e : ℝ)
    (tailTerms symTerms : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (value : Space (nextLevel j).val × Space (nextLevel j).val → ℂ) :
    ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
        hparent htail hsym, value idx.val =
      ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s = e then
          value (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) else 0 := by
  classical
  let pairs := (tailTerms.product symTerms).filter fun q => q.1 + q.2 = e
  let Index := RawProductIndex (weightFamily T.atlas p π j)
    (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j) (Fin.snoc α e)
  let idxSet := derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
    hparent htail hsym
  let pairValue (q : ℝ × ℝ) : ℂ :=
    value (Fin.snoc α q.1, Fin.snoc (0 : Space j.val) q.2)
  let i : ∀ q ∈ pairs, Index := fun q hq =>
    ⟨(Fin.snoc α q.1, Fin.snoc (0 : Space j.val) q.2), by
      have hmem := Finset.mem_filter.mp hq
      have hc := htail q.1 (Finset.mem_product.mp hmem.1).1
      have hs := hsym q.2 (Finset.mem_product.mp hmem.1).2
      have hfiber := deriv_self_band_fiber_mem T slot σ sign j α q.1 q.2 hparent hc hs
      exact hmem.2 ▸ hfiber⟩
  let jfun : ∀ idx ∈ idxSet, ℝ × ℝ := fun idx _ =>
    (idx.val.1 (Fin.last j.val), idx.val.2 (Fin.last j.val))
  have hreadL (c : ℝ) :
      (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) = c := Fin.snoc_last _ _
  have hreadR (s : ℝ) :
      (Fin.snoc (0 : Space j.val) s : Space (j.val + 1)) (Fin.last j.val) = s :=
    Fin.snoc_last _ _
  have hsumPairs : ∑ q ∈ pairs, pairValue q = ∑ idx ∈ idxSet, value idx.val := by
    refine Finset.sum_bij'
      (fun q hq => i q hq)
      (fun idx hidx => jfun idx hidx)
      ?hi ?hj ?hleft ?hright ?hweight
    · intro q hq
      apply (deriv_self_band_index_pair_mem T slot σ j α e tailTerms symTerms
        hparent htail hsym (i q hq)).mpr
      have hmem := Finset.mem_filter.mp hq
      exact ⟨q.1, (Finset.mem_product.mp hmem.1).1, q.2,
        (Finset.mem_product.mp hmem.1).2, hmem.2, rfl⟩
    · intro idx hidx
      obtain ⟨c, hc, s, hs, hsum, hval⟩ :=
        (deriv_self_band_index_pair_mem T slot σ j α e tailTerms symTerms
          hparent htail hsym idx).mp hidx
      have hL : idx.val.1 (Fin.last j.val) = c := by
        have hvec : idx.val.1 = (Fin.snoc α c : Space (j.val + 1)) := congrArg Prod.fst hval
        exact hvec ▸ hreadL c
      have hR : idx.val.2 (Fin.last j.val) = s := by
        have hvec : idx.val.2 = (Fin.snoc (0 : Space j.val) s : Space (j.val + 1)) :=
          congrArg Prod.snd hval
        exact hvec ▸ hreadR s
      have hjEq : jfun idx hidx = (c, s) := Prod.ext hL hR
      rw [hjEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hs⟩, hsum⟩
    · intro q hq
      apply Prod.ext
      · exact hreadL q.1
      · exact hreadR q.2
    · intro idx hidx
      obtain ⟨c, hc, s, hs, hsum, hval⟩ :=
        (deriv_self_band_index_pair_mem T slot σ j α e tailTerms symTerms
          hparent htail hsym idx).mp hidx
      have hL : idx.val.1 (Fin.last j.val) = c := by
        have hvec : idx.val.1 = (Fin.snoc α c : Space (j.val + 1)) := congrArg Prod.fst hval
        exact hvec ▸ hreadL c
      have hR : idx.val.2 (Fin.last j.val) = s := by
        have hvec : idx.val.2 = (Fin.snoc (0 : Space j.val) s : Space (j.val + 1)) :=
          congrArg Prod.snd hval
        exact hvec ▸ hreadR s
      have hjEq : jfun idx hidx = (c, s) := Prod.ext hL hR
      have hmem : (c, s) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hs⟩, hsum⟩
      have hmove (q : ℝ × ℝ) (hq : q ∈ pairs) (hqEq : q = (c, s)) : i q hq = idx := by
        subst hqEq
        apply Subtype.ext
        exact hval.symm
      have hq : jfun idx hidx ∈ pairs := by
        rw [hjEq]
        exact hmem
      apply Subtype.ext
      exact congrArg Subtype.val (hmove (jfun idx hidx) hq hjEq)
    · intro q hq
      rfl
  have hpairs : ∑ q ∈ pairs, pairValue q =
      ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s = e then pairValue (c, s) else 0 := by
    have hfilter := Finset.sum_filter (s := tailTerms.product symTerms)
      (fun q => q.1 + q.2 = e) pairValue
    have hprod := Finset.sum_product' (s := tailTerms) (t := symTerms)
      (fun c s => if c + s = e then pairValue (c, s) else 0)
    exact hfilter.trans hprod
  simpa [idxSet, pairValue, pairs] using hsumPairs.symm.trans hpairs

set_option maxHeartbeats 2000000 in
/-- One real sum picks out the term whose index equals a fixed sum, and vanishes when that sum is absent. -/
private theorem deriv_sum_indicator_match
    (output : Finset ℝ) (c s : ℝ) (term : ℝ → ℂ) :
    (∑ e ∈ output, if c + s = e then term e else 0) =
      if c + s ∈ output then term (c + s) else 0 := by
  classical
  by_cases hmem : c + s ∈ output
  · rw [Finset.sum_eq_single_of_mem (c + s) hmem]
    · rw [if_pos rfl, if_pos hmem]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
  · rw [if_neg hmem]
    refine Finset.sum_eq_zero ?_
    intro e he
    have hne : c + s ≠ e := by
      intro heq
      exact hmem (heq ▸ he)
    rw [if_neg hne]

set_option maxHeartbeats 2000000 in
/-- Retained pairs whose sum lies in the output truncation regroup by that output exponent. -/
private theorem deriv_self_band_output_pair_sum
    {sign : Bool} (j : Fin m) (α : Space j.val)
    (tailTerms symTerms output : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (body : ℝ → Space (nextLevel j).val × Space (nextLevel j).val → ℂ) :
    (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
      if c + s ∈ output then
        body (c + s) (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) else 0) =
      ∑ e ∈ output,
        ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
            hparent htail hsym, body e idx.val := by
  classical
  let term (c s e : ℝ) : ℂ :=
    body e (Fin.snoc α c, Fin.snoc (0 : Space j.val) s)
  have hslice (c s : ℝ) :
      (∑ e ∈ output, if c + s = e then term c s e else 0) =
        if c + s ∈ output then term c s (c + s) else 0 :=
    deriv_sum_indicator_match output c s (term c s)
  have htriple :
      (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∈ output then term c s (c + s) else 0) =
        ∑ e ∈ output, ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
          if c + s = e then term c s e else 0 := by
    calc
      _ = ∑ c ∈ tailTerms, ∑ s ∈ symTerms, ∑ e ∈ output,
            if c + s = e then term c s e else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro s _
        exact (hslice c s).symm
      _ = ∑ c ∈ tailTerms, ∑ e ∈ output, ∑ s ∈ symTerms,
            if c + s = e then term c s e else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  refine htriple.trans ?_
  apply Finset.sum_congr rfl
  intro e _
  exact (deriv_self_band_retained_pair_sum T slot σ j α e tailTerms symTerms
    hparent htail hsym (fun v => body e v)).symm

end

set_option maxHeartbeats 2000000 in
/-- Retained pair convolutions split into the output self-band indices and the pairs
whose sum misses the output truncation. -/
private theorem deriv_retained_pair_convolution_split
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j) (α : Space j.val)
    (tailTerms symTerms output : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hql : j.val < (nextLevel j).val)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
      derivTransition_wordConvolution (weight (c + s))
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word) =
      (∑ e ∈ output,
        ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
            hparent htail hsym,
          derivTransition_wordConvolution (weight e)
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              idx.val.1 idx.val.2 v z) word) +
      ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then
          derivTransition_wordConvolution (weight (c + s))
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
        else 0 := by
  classical
  let convAt (c s : ℝ) : ℂ :=
    derivTransition_wordConvolution (weight (c + s))
      (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
        (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
  let onIndex (e : ℝ) (v : Space (nextLevel j).val × Space (nextLevel j).val) : ℂ :=
    derivTransition_wordConvolution (weight e)
      (fun w => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql v.1 v.2 w z) word
  have hpiece (t : ℂ) (h : Prop) [Decidable h] :
      t = (if h then t else 0) + (if ¬ h then t else 0) := by
    by_cases hh : h
    · rw [if_pos hh, if_neg (fun nh => nh hh), add_zero]
    · rw [if_neg hh, if_pos hh, zero_add]
  have hsum :
      ∑ c ∈ tailTerms, ∑ s ∈ symTerms, convAt c s =
        ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
          ((if c + s ∈ output then convAt c s else 0) +
            (if c + s ∉ output then convAt c s else 0)) := by
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro s _
    exact hpiece (convAt c s) (c + s ∈ output)
  have hadd :
      ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
          ((if c + s ∈ output then convAt c s else 0) +
            (if c + s ∉ output then convAt c s else 0)) =
        (∑ c ∈ tailTerms, ∑ s ∈ symTerms, if c + s ∈ output then convAt c s else 0) +
          ∑ c ∈ tailTerms, ∑ s ∈ symTerms, if c + s ∉ output then convAt c s else 0 := by
    simp_rw [Finset.sum_add_distrib]
  have hkeep := deriv_self_band_output_pair_sum T slot σ j α tailTerms symTerms output
    hparent htail hsym onIndex
  have hkeep' :
      (∑ c ∈ tailTerms, ∑ s ∈ symTerms, if c + s ∈ output then convAt c s else 0) =
        ∑ e ∈ output,
          ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
              hparent htail hsym, onIndex e idx.val := by
    simpa [convAt, onIndex] using hkeep
  calc
    _ = ∑ c ∈ tailTerms, ∑ s ∈ symTerms, convAt c s := by simp [convAt]
    _ = (∑ c ∈ tailTerms, ∑ s ∈ symTerms, if c + s ∈ output then convAt c s else 0) +
          ∑ c ∈ tailTerms, ∑ s ∈ symTerms, if c + s ∉ output then convAt c s else 0 :=
      hsum.trans hadd
    _ = _ := by
      rw [hkeep']

set_option maxHeartbeats 2000000 in
/-- A subtype sum of retained pair convolutions splits into the output self-band
indices and the pairs whose sum misses the output truncation. -/
private theorem deriv_subtype_retained_pair_convolution_split
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j) (α : Space j.val)
    (tailTerms symTerms output : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hql : j.val < (nextLevel j).val)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ c : tailTerms, ∑ s ∈ symTerms,
      derivTransition_wordConvolution (weight (c.val + s))
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c.val) (Fin.snoc (0 : Space j.val) s) v z) word) =
      (∑ e ∈ output,
        ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
            hparent htail hsym,
          derivTransition_wordConvolution (weight e)
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              idx.val.1 idx.val.2 v z) word) +
      ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then
          derivTransition_wordConvolution (weight (c + s))
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
        else 0 := by
  classical
  let pairSum (c : ℝ) : ℂ :=
    ∑ s ∈ symTerms,
      derivTransition_wordConvolution (weight (c + s))
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
  have hcoe : ∑ c : tailTerms, pairSum c.val = ∑ c ∈ tailTerms, pairSum c := by
    simpa using (Finset.sum_coe_sort (s := tailTerms) (f := pairSum))
  have hsplit := deriv_retained_pair_convolution_split T slot σ L Ls j hp α
    tailTerms symTerms output hparent htail hsym hql weight word z
  have hfin :
      ∑ c ∈ tailTerms, pairSum c =
        (∑ e ∈ output,
          ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
              hparent htail hsym,
            derivTransition_wordConvolution (weight e)
              (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
                idx.val.1 idx.val.2 v z) word) +
        ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
          if c + s ∉ output then
            derivTransition_wordConvolution (weight (c + s))
              (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
                (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
          else 0 := by
    simpa [pairSum] using hsplit
  simpa [pairSum] using hcoe.trans hfin

/-- Convolution on the right distributes over a list sum. -/
private theorem derivTransition_wordConvolution_list_sum
    {d : ℕ} {α : Type*} (xs : List α)
    (f : List (ComplexDerivativeSlot d) → ℂ)
    (g : α → List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    derivTransition_wordConvolution f (fun u => (xs.map (fun a => g a u)).sum) word =
      (xs.map fun a => derivTransition_wordConvolution f (g a) word).sum := by
  induction xs with
  | nil => simp [derivTransition_wordConvolution]
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [derivTransition_wordConvolution_add_right, ih]

set_option maxHeartbeats 2000000 in
/-- The earlier bands of one output child are the live snoc pairs on those bands. -/
private theorem deriv_snoc_earlier_bands_sum
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (α : Space j.val) (e : ℝ)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
          dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word =
      ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
        if hq : p ≤ q then
          if hqj : q.val < j.val then
            if hql : q.val < (nextLevel j).val then
              ∑ u : RawProductIndex (weightFamily T.atlas p π q)
                  (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign (nextLevel j)
                  (Fin.snoc α e),
                if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
                    UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
                  ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                    derivTransition_wordConvolution weight
                      (derivTransition_wordConvolution
                        (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                        (fun w =>
                          ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
                      word
                else 0
            else 0
          else 0
        else 0).sum := by
  classical
  have hlist := derivTransition_wordConvolution_list_sum
    (dBandsAt (p := p) ⟨j.castSucc, α⟩) weight
    (fun q v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z) word
  rw [hlist]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro q hqmem
  obtain ⟨hpq, hlt⟩ := dMem_bandsAt (p := p) hqmem
  have hqj : q.val < j.val := by
    have hfst : (⟨j.castSucc, α⟩ : PacketLabel m).1 = j.castSucc := rfl
    have hval : (j.castSucc).val = j.val := rfl
    exact hval ▸ hfst ▸ hlt
  have hEq : (nextLevel j).val = j.val + 1 := rfl
  have hql : q.val < (nextLevel j).val := hEq.symm ▸ Nat.lt_succ_of_lt hqj
  have hfiber := deriv_snoc_earlier_band_fiber_sum T slot σ L Ls (sign := sign)
    j q hpq hqj hql α e weight word z
  rw [dif_pos hpq, dif_pos hqj, dif_pos hql]
  exact hfiber

set_option maxHeartbeats 2000000 in
/-- The child fibers of the output truncation, at one band, are the source pairs of that
band's raw product. A child of another band has an empty fiber here. -/
private theorem deriv_output_child_fiber_source_regroup
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (value : Space (j.val + 1) × Space (j.val + 1) → ℂ) :
    (∑ c ∈ τ.terms,
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α c),
        value u.val) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree sign j u.val.2) + 1)).terms,
          ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
            if a + b ∈ τ.terms then
              value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) else 0 := by
  classical
  let outputRP := (sourcePrefixTruncation
    (rawProductTree T.atlas.tree (symAtlas T.atlas σ q).tree) sign j α M).terms
  let fiber (c : ℝ) : ℂ :=
    ∑ u : RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α c),
      value u.val
  have hkeep (c : ℝ)
      (hraw : c ∈ rawProductChildren T.atlas.tree (symAtlas T.atlas σ q).tree sign j α)
      (hcut : c < max 0 M + 1) : c ∈ τ.terms := by
    have hchild : c ∈ (derivAtlas T slot σ).tree.children sign j α := by
      rw [(derivAtlas_spec T slot σ).1]
      refine Or.inr ?_
      exact Set.mem_iUnion₂.mpr
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, hraw⟩
    have hsource : c ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M).terms :=
      ((sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M).exact_terms c).mpr
        ⟨hchild, hcut⟩
    simpa [hτ] using hsource
  have hsub : outputRP ⊆ τ.terms := by
    intro c hc
    have hp := ((sourcePrefixTruncation
      (rawProductTree T.atlas.tree (symAtlas T.atlas σ q).tree) sign j α M).exact_terms c).mp hc
    exact hkeep c hp.1 hp.2
  have hzero (c : ℝ) (hc : c ∈ τ.terms \ outputRP) : fiber c = 0 := by
    refine Finset.sum_eq_zero ?_
    intro u _
    exfalso
    have hnative : u.val ∈ rawPrefixProductFiber (weightFamily T.atlas p π q).tree
        (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign
        (Nat.le_of_lt_succ (nextLevel j).isLt) (Fin.snoc α c) := by
      simpa [rawProductFiberFinset] using u.property
    let hd : j.val + 1 ≤ m := by omega
    have hu : u.val ∈ rawPrefixProductFiber (weightFamily T.atlas p π q).tree
        (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign hd (Fin.snoc α c) :=
      proof_irrel _ hd ▸ hnative
    have hraw0 := rawProductChild_of_prefixFiber (weightFamily T.atlas p π q).tree
      (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign j α c (proof_irrel hd _ ▸ hu)
    have hraw : c ∈ rawProductChildren T.atlas.tree (symAtlas T.atlas σ q).tree sign j α := by
      simpa [weightFamily, prefixFamily] using hraw0
    have hτc : c ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M).terms := by
      simpa [hτ] using (Finset.mem_sdiff.mp hc).1
    have hcut :=
      ((sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M).exact_terms c).mp hτc |>.2
    have hin : c ∈ outputRP :=
      ((sourcePrefixTruncation (rawProductTree T.atlas.tree (symAtlas T.atlas σ q).tree)
        sign j α M).exact_terms c).mpr ⟨hraw, hcut⟩
    exact (Finset.mem_sdiff.mp hc).2 hin
  have hleft : (∑ c ∈ τ.terms, fiber c) = ∑ c ∈ outputRP, fiber c := by
    have hz : (∑ c ∈ τ.terms \ outputRP, fiber c) = 0 := Finset.sum_eq_zero hzero
    calc
      (∑ c ∈ τ.terms, fiber c) =
          (∑ c ∈ τ.terms \ outputRP, fiber c) + ∑ c ∈ outputRP, fiber c :=
        (Finset.sum_sdiff hsub).symm
      _ = 0 + ∑ c ∈ outputRP, fiber c := by rw [hz]
      _ = ∑ c ∈ outputRP, fiber c := by rw [zero_add]
  have hregroup := deriv_rawProduct_source_children_regroup
    (weightFamily T.atlas p π q) (prefixFamily (symAtlas T.atlas σ q) q 0) sign j α M value
  have hindic :
      (∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree sign j u.val.2) + 1)).terms,
          ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
            if a + b ∈ outputRP then
              value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) else 0) =
        ∑ u : RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
          ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
              (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree sign j u.val.2) + 1)).terms,
            ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
                (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
              if a + b ∈ τ.terms then
                value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have haChild : a ∈ T.atlas.tree.children sign j u.val.1 :=
      ((sourcePrefixTruncation T.atlas.tree sign j u.val.1
        (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree sign j u.val.2) + 1)).exact_terms
        a).mp ha |>.1
    have hbChild : b ∈ (symAtlas T.atlas σ q).tree.children sign j u.val.2 :=
      ((sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
        (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).exact_terms
        b).mp hb |>.1
    let hdCast : (j.castSucc).val ≤ m := Nat.le_of_lt_succ (j.castSucc).isLt
    have hsetW : u.val ∈ rawPrefixProductFiber (weightFamily T.atlas p π q).tree
        (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign hdCast α := by
      have hfin : u.val ∈ (finite_rawPrefixProductFiber (weightFamily T.atlas p π q).tree
          (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign hdCast α).toFinset := by
        simpa [rawProductFiberFinset] using u.property
      exact (finite_rawPrefixProductFiber (weightFamily T.atlas p π q).tree
        (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign hdCast α).mem_toFinset.mp hfin
    have hset : u.val ∈ rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ q).tree
        sign (Nat.le_of_lt j.isLt) α := by
      simpa [weightFamily, prefixFamily] using
        proof_irrel hdCast (Nat.le_of_lt j.isLt) ▸ hsetW
    let hdSucc : j.val + 1 ≤ m := Nat.succ_le_of_lt j.isLt
    have hpair : (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) ∈
        rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ q).tree sign hdSucc
          (Fin.snoc α (a + b)) :=
      (deriv_rawPrefixProductFiber_snoc_iff_local T.atlas.tree
        (symAtlas T.atlas σ q).tree sign j α (a + b) hdSucc u.val.1 u.val.2 a b).mpr
        ⟨hset, haChild, hbChild, rfl⟩
    have hraw : a + b ∈ rawProductChildren T.atlas.tree (symAtlas T.atlas σ q).tree
        sign j α :=
      rawProductChild_of_prefixFiber T.atlas.tree (symAtlas T.atlas σ q).tree
        sign j α (a + b) (proof_irrel hdSucc _ ▸ hpair)
    have hiff : a + b ∈ outputRP ↔ a + b ∈ τ.terms := by
      constructor
      · intro hmem
        have hp := ((sourcePrefixTruncation
          (rawProductTree T.atlas.tree (symAtlas T.atlas σ q).tree) sign j α M).exact_terms
          (a + b)).mp hmem
        exact hkeep (a + b) hp.1 hp.2
      · intro hmem
        have hτc : a + b ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree
            sign j α M).terms := by simpa [hτ] using hmem
        have hcut := ((sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M).exact_terms
          (a + b)).mp hτc |>.2
        exact ((sourcePrefixTruncation
          (rawProductTree T.atlas.tree (symAtlas T.atlas σ q).tree) sign j α M).exact_terms
          (a + b)).mpr ⟨hraw, hcut⟩
    by_cases hmem : a + b ∈ outputRP
    · rw [if_pos hmem, if_pos (hiff.mp hmem)]
    · rw [if_neg hmem, if_neg (fun h => hmem (hiff.mpr h))]
  suffices hmain :
      (∑ c ∈ τ.terms, fiber c) =
        ∑ u : RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
          ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
              (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree sign j u.val.2) + 1)).terms,
            ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
                (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
              if a + b ∈ τ.terms then
                value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) else 0 by
    dsimp only [fiber] at hmain
    exact hmain
  calc
    (∑ c ∈ τ.terms, fiber c) = ∑ c ∈ outputRP, fiber c := hleft
    _ = ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation (weightFamily T.atlas p π q).tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound
              (prefixFamily (symAtlas T.atlas σ q) q 0).tree sign j u.val.2) + 1)).terms,
          ∑ b ∈ (sourcePrefixTruncation (prefixFamily (symAtlas T.atlas σ q) q 0).tree
              sign j u.val.2
              (max 0 M - min 0 (childLowerBound (weightFamily T.atlas p π q).tree
                sign j u.val.1) + 1)).terms,
            if a + b ∈ (sourcePrefixTruncation (rawProductTree
                (weightFamily T.atlas p π q).tree
                (prefixFamily (symAtlas T.atlas σ q) q 0).tree) sign j α M).terms then
              value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) else 0 := by
      dsimp only [fiber, outputRP]
      exact hregroup
    _ = _ := hindic

/-- Indicator sums over a pair of finsets agree on subsets once a pair that meets
the output set cannot sit in either complement. -/
private theorem deriv_kept_pair_sum_subset
    (left right keptLeft keptRight output : Finset ℝ)
    (hleft : keptLeft ⊆ left) (hright : keptRight ⊆ right)
    (hmem : ∀ a ∈ left, ∀ b ∈ right, a + b ∈ output → a ∈ keptLeft ∧ b ∈ keptRight)
    (jet : ℝ → ℝ → ℂ) :
    (∑ a ∈ left, ∑ b ∈ right, if a + b ∈ output then jet a b else 0) =
      ∑ a ∈ keptLeft, ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 := by
  classical
  have hinner (a : ℝ) (ha : a ∈ left) :
      (∑ b ∈ right, if a + b ∈ output then jet a b else 0) =
        ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 := by
    have hzero :
        (∑ b ∈ right \ keptRight, if a + b ∈ output then jet a b else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro b hb
      have hbR := (Finset.mem_sdiff.mp hb).1
      have hnot : ¬ a + b ∈ output := by
        intro hout
        exact (Finset.mem_sdiff.mp hb).2 (hmem a ha b hbR hout).2
      rw [if_neg hnot]
    calc
      (∑ b ∈ right, if a + b ∈ output then jet a b else 0) =
          (∑ b ∈ right \ keptRight, if a + b ∈ output then jet a b else 0) +
            ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 :=
        (Finset.sum_sdiff hright).symm
      _ = 0 + ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 := by rw [hzero]
      _ = ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 := by rw [zero_add]
  have houter :
      (∑ a ∈ left \ keptLeft,
        ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    refine Finset.sum_eq_zero ?_
    intro b hb
    have haL := (Finset.mem_sdiff.mp ha).1
    have hbR : b ∈ right := hright hb
    have hnot : ¬ a + b ∈ output := by
      intro hout
      exact (Finset.mem_sdiff.mp ha).2 (hmem a haL b hbR hout).1
    rw [if_neg hnot]
  calc
    (∑ a ∈ left, ∑ b ∈ right, if a + b ∈ output then jet a b else 0) =
        ∑ a ∈ left, ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hinner a ha
    _ = (∑ a ∈ left \ keptLeft,
          ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0) +
        ∑ a ∈ keptLeft, ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 :=
      (Finset.sum_sdiff hleft).symm
    _ = 0 + ∑ a ∈ keptLeft, ∑ b ∈ keptRight,
          if a + b ∈ output then jet a b else 0 := by rw [houter]
    _ = ∑ a ∈ keptLeft, ∑ b ∈ keptRight, if a + b ∈ output then jet a b else 0 := by
      rw [zero_add]

/-- A source pair whose sum is an output child lies in both factor transition
truncations. Each coordinate is strictly below the budget lowered by the partner's
least child. -/
private theorem deriv_output_pair_in_factor_transition
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {sign : Bool} (j q : Fin m) (hq : p ≤ q)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (pr : Space j.val × Space j.val)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨sign, j, pr.1,
        lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hq).atlas A E (fun i => Ls i q hq)
      ⟨sign, j, pr.2,
        lowBudget M (childLowerBound T.atlas.tree sign j pr.1)⟩ Hs Ks)
    {a b : ℝ}
    (haChild : a ∈ T.atlas.tree.children sign j pr.1)
    (hbChild : b ∈ (symAtlas T.atlas σ q).tree.children sign j pr.2)
    (hab : a + b ∈ τ.terms) :
    a ∈ tr.truncation.terms ∧ b ∈ trs.truncation.terms := by
  have htree : (symAtlas T.atlas σ q).tree = (σ q hq).atlas.tree := by
    simp [symAtlas, hq]
  have hbSym : b ∈ (σ q hq).atlas.tree.children sign j pr.2 := htree ▸ hbChild
  have hLsym : childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2 ≤ b :=
    childLowerBound_le _ _ _ _ hbChild
  have hLtail : childLowerBound T.atlas.tree sign j pr.1 ≤ a :=
    childLowerBound_le _ _ _ _ haChild
  have hsum : a + b < max 0 M + 1 := by
    have hterms := ((sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M).exact_terms
      (a + b)).mp (by simpa [hτ] using hab)
    exact hterms.2
  have hminSym : min 0 (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2) ≤ b :=
    (min_le_right _ _).trans hLsym
  have hminTail : min 0 (childLowerBound T.atlas.tree sign j pr.1) ≤ a :=
    (min_le_right _ _).trans hLtail
  have haBudget : a < lowBudget M
      (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2) := by
    unfold lowBudget
    nlinarith
  have hbBudget : b < lowBudget M (childLowerBound T.atlas.tree sign j pr.1) := by
    unfold lowBudget
    nlinarith
  refine ⟨(tr.truncation.exact_terms a).mpr ⟨haChild, haBudget.trans tr.truncation.deeper⟩,
    (trs.truncation.exact_terms b).mpr ⟨hbSym, hbBudget.trans trs.truncation.deeper⟩⟩

/-- On one live parent, the output indicator over the source factor children agrees
with the same indicator over the two factor transition truncations. -/
private theorem deriv_live_parent_indicator_swap
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {sign : Bool} (j q : Fin m) (hq : p ≤ q)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (pr : Space j.val × Space j.val)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨sign, j, pr.1,
        lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hq).atlas A E (fun i => Ls i q hq)
      ⟨sign, j, pr.2,
        lowBudget M (childLowerBound T.atlas.tree sign j pr.1)⟩ Hs Ks)
    (jet : ℝ → ℝ → ℂ) :
    (∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j pr.1
        (lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2))).terms,
      ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
          (lowBudget M (childLowerBound T.atlas.tree sign j pr.1))).terms,
        if a + b ∈ τ.terms then jet a b else 0) =
      ∑ a ∈ tr.truncation.terms, ∑ b ∈ trs.truncation.terms,
        if a + b ∈ τ.terms then jet a b else 0 := by
  have hsubL : tr.truncation.terms ⊆
      (sourcePrefixTruncation T.atlas.tree sign j pr.1
        (lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2))).terms :=
    Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
      tr.truncation tr.truncation_terms
  have hsubR : trs.truncation.terms ⊆
      (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
        (lowBudget M (childLowerBound T.atlas.tree sign j pr.1))).terms := by
    intro b hb
    have hsource : b ∈ (sourcePrefixTruncation (σ q hq).atlas.tree sign j pr.2
        (lowBudget M (childLowerBound T.atlas.tree sign j pr.1))).terms :=
      Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
        trs.truncation trs.truncation_terms hb
    have htree : (symAtlas T.atlas σ q).tree = (σ q hq).atlas.tree := by
      simp [symAtlas, hq]
    exact htree.symm ▸ hsource
  have hmem : ∀ a ∈ (sourcePrefixTruncation T.atlas.tree sign j pr.1
        (lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2))).terms,
      ∀ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
          (lowBudget M (childLowerBound T.atlas.tree sign j pr.1))).terms,
      a + b ∈ τ.terms →
      a ∈ tr.truncation.terms ∧ b ∈ trs.truncation.terms := by
    intro a ha b hb hab
    have haChild : a ∈ T.atlas.tree.children sign j pr.1 :=
      ((sourcePrefixTruncation T.atlas.tree sign j pr.1
        (lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2))).exact_terms
        a).mp ha |>.1
    have hbChild : b ∈ (symAtlas T.atlas σ q).tree.children sign j pr.2 :=
      ((sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
        (lowBudget M (childLowerBound T.atlas.tree sign j pr.1))).exact_terms
        b).mp hb |>.1
    exact deriv_output_pair_in_factor_transition T slot σ R L Ls j q hq α M τ hτ pr
      H K tr Hs Ks trs haChild hbChild hab
  exact deriv_kept_pair_sum_subset
    (sourcePrefixTruncation T.atlas.tree sign j pr.1
      (lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2))).terms
    (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
      (lowBudget M (childLowerBound T.atlas.tree sign j pr.1))).terms
    tr.truncation.terms trs.truncation.terms τ.terms hsubL hsubR hmem jet

/-- On a child fiber of `Fin.snoc α e`, the last coordinates sum to `e`. -/
private theorem deriv_child_fiber_last_sum
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (e : ℝ)
    (u : RawProductIndex A B sign j.succ (Fin.snoc α e)) :
    u.val.1 (Fin.last j.val) + u.val.2 (Fin.last j.val) = e := by
  have hu := rawProductIndex_mem A B sign j.succ (Fin.snoc α e) u
  rcases hu with ⟨_, _, hsum⟩
  have hl := congrFun hsum (Fin.last j.val)
  simpa only [Pi.add_apply, Fin.snoc_last] using hl

set_option maxHeartbeats 2000000 in
/-- One earlier band, summed over the output children, is the source-factor indicator
of the live snoc convolutions. The rate on each pair is the sum of its exponents. -/
private theorem deriv_earlier_band_source_pairs
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ τ.terms,
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
        if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
          ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight e)
              (derivTransition_wordConvolution
                (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                (fun w => ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
              word
        else 0) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
              sign j u.val.2) + 1)).terms,
          ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
            if a + b ∈ τ.terms then
              (if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u.val.1 a⟩ ∧
                  UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u.val.2 b⟩ then
                ((Fin.init (Fin.snoc u.val.1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                  derivTransition_wordConvolution (weight (a + b))
                    (derivTransition_wordConvolution
                      (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u.val.1 a⟩).jet w z)
                      (fun w =>
                        ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u.val.2 b⟩).jet w z))
                    word
              else 0)
            else 0 := by
  classical
  let value : Space (j.val + 1) × Space (j.val + 1) → ℂ := fun v =>
    if hboth : UnderPrefix p π ⟨nextLevel j, v.1⟩ ∧
        UnderPrefix q 0 ⟨nextLevel j, v.2⟩ then
      ((Fin.init v.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
        derivTransition_wordConvolution
          (weight (v.1 (Fin.last j.val) + v.2 (Fin.last j.val)))
          (derivTransition_wordConvolution
            (fun w => (L.raw sign ⟨nextLevel j, v.1⟩).jet w z)
            (fun w => ((Ls q hq).raw sign ⟨nextLevel j, v.2⟩).jet w z))
          word
    else 0
  have hpoint (e : ℝ)
      (u : RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e)) :
      (if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
          UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
        ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          derivTransition_wordConvolution (weight e)
            (derivTransition_wordConvolution
              (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
              (fun w => ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
            word
      else 0) = value u.val := by
    have hlast := deriv_child_fiber_last_sum
      (weightFamily T.atlas p π q) (prefixFamily (symAtlas T.atlas σ q) q 0)
      sign j α e u
    dsimp only [value]
    by_cases hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
        UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩
    · rw [dif_pos hboth, dif_pos hboth, hlast]
    · rw [dif_neg hboth, dif_neg hboth]
  have hleft :
      (∑ e ∈ τ.terms,
        ∑ u : RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
          if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
              UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
            ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
              derivTransition_wordConvolution (weight e)
                (derivTransition_wordConvolution
                  (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                  (fun w => ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
                word
          else 0) =
        ∑ e ∈ τ.terms,
          ∑ u : RawProductIndex (weightFamily T.atlas p π q)
              (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
            value u.val := by
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro u _
    exact hpoint e u
  have hregroup := deriv_output_child_fiber_source_regroup T slot σ j q hq α M τ hτ value
  have hvalue
      (u : RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α)
      (a b : ℝ) :
      value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) =
        (if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u.val.1 a⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u.val.2 b⟩ then
          ((Fin.init (Fin.snoc u.val.1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight (a + b))
              (derivTransition_wordConvolution
                (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u.val.1 a⟩).jet w z)
                (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u.val.2 b⟩).jet w z))
              word
        else 0) := by
    let v1 : Space (j.val + 1) := Fin.snoc u.val.1 a
    let v2 : Space (j.val + 1) := Fin.snoc u.val.2 b
    let pairTerm (x1 x2 : Space (j.val + 1)) (r : ℝ) : ℂ :=
      if hboth : UnderPrefix p π ⟨nextLevel j, x1⟩ ∧ UnderPrefix q 0 ⟨nextLevel j, x2⟩ then
        ((Fin.init x1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          derivTransition_wordConvolution (weight r)
            (derivTransition_wordConvolution
              (fun w => (L.raw sign ⟨nextLevel j, x1⟩).jet w z)
              (fun w => ((Ls q hq).raw sign ⟨nextLevel j, x2⟩).jet w z))
            word
      else 0
    have hread : value (v1, v2) =
        pairTerm v1 v2 (v1 (Fin.last j.val) + v2 (Fin.last j.val)) := by
      dsimp only [value, pairTerm]
    have ha : v1 (Fin.last j.val) = a := by
      dsimp only [v1]
      exact Fin.snoc_last _ _
    have hb : v2 (Fin.last j.val) = b := by
      dsimp only [v2]
      exact Fin.snoc_last _ _
    have hshift : pairTerm v1 v2 (v1 (Fin.last j.val) + v2 (Fin.last j.val)) =
        pairTerm v1 v2 (a + b) := by
      rw [ha, hb]
    have hmain : value (v1, v2) = pairTerm v1 v2 (a + b) := hread.trans hshift
    dsimp only [v1, v2, pairTerm] at hmain
    exact hmain
  calc
    _ = ∑ e ∈ τ.terms,
          ∑ u : RawProductIndex (weightFamily T.atlas p π q)
              (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
            value u.val := hleft
    _ = ∑ u : RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
          ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
              (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
                sign j u.val.2) + 1)).terms,
            ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
                (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
              if a + b ∈ τ.terms then
                value (Fin.snoc u.val.1 a, Fin.snoc u.val.2 b) else 0 := hregroup
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hmem : a + b ∈ τ.terms
      · rw [if_pos hmem, if_pos hmem]
        exact hvalue u a b
      · rw [if_neg hmem, if_neg hmem]

/-- A snoc past a band `r ≤ j` lies under a prefix exactly when the parent prefix does.
The tested coordinates sit strictly before the last place, which `Fin.snoc` copies. -/
private theorem deriv_snoc_underPrefix_iff_parent
    {r : Fin m} (ρ : Space r.val) {j : Fin m} (hrj : r.val ≤ j.val)
    (α : Space j.val) (a : ℝ) :
    UnderPrefix r ρ ⟨nextLevel j, Fin.snoc α a⟩ ↔
      UnderPrefix r ρ ⟨j.castSucc, α⟩ := by
  constructor
  · rintro ⟨h, hcoord⟩
    refine ⟨hrj, fun k => ?_⟩
    have hk : k.val < j.val := lt_of_lt_of_le k.isLt hrj
    have hEq : (nextLevel j).val = j.val + 1 := rfl
    let iChild : Fin (j.val + 1) := ⟨k.val, hEq ▸ lt_of_lt_of_le k.isLt h⟩
    have hbase : (Fin.snoc α a : Space (j.val + 1)) iChild = ρ k := hcoord k
    have hidx : iChild = Fin.castSucc ⟨k.val, hk⟩ := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc] at hbase
    have hidxP : (⟨k.val, hk⟩ : Fin j.val) =
        ⟨k.val, lt_of_lt_of_le k.isLt hrj⟩ := Fin.ext rfl
    rw [hidxP] at hbase
    exact hbase
  · rintro ⟨h, hcoord⟩
    refine ⟨Nat.le_succ_of_le hrj, fun k => ?_⟩
    have hk : k.val < j.val := lt_of_lt_of_le k.isLt hrj
    have hEq : (nextLevel j).val = j.val + 1 := rfl
    have hparent : α ⟨k.val, hk⟩ = ρ k := by
      have hidxP : (⟨k.val, lt_of_lt_of_le k.isLt h⟩ : Fin (j.castSucc).val) =
          ⟨k.val, hk⟩ := Fin.ext rfl
      have hraw := hcoord k
      rw [hidxP] at hraw
      exact hraw
    let iChild : Fin (j.val + 1) :=
      ⟨k.val, hEq ▸ lt_of_lt_of_le k.isLt (Nat.le_succ_of_le hrj)⟩
    have hidx : iChild = Fin.castSucc ⟨k.val, hk⟩ := Fin.ext rfl
    have hbase : (Fin.snoc α a : Space (j.val + 1)) iChild = ρ k := by
      rw [hidx, Fin.snoc_castSucc]
      exact hparent
    exact hbase

/-- On a parent that misses either prefix, every snoc indicator is zero. -/
private theorem deriv_dead_parent_snoc_sum_zero
    (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (left right : Finset ℝ) (u1 u2 : Space j.val)
    (hdead : ¬ (UnderPrefix p π ⟨j.castSucc, u1⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, u2⟩))
    (jet : ℝ → ℝ → ℂ) :
    (∑ a ∈ left, ∑ b ∈ right,
      if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
          UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then jet a b else 0) = 0 := by
  have hqle : q.val ≤ j.val := Nat.le_of_lt hqj
  have hpq : p.val ≤ q.val := hq
  have hpj : p.val ≤ j.val := Nat.le_trans hpq hqle
  refine Finset.sum_eq_zero ?_
  intro a _
  refine Finset.sum_eq_zero ?_
  intro b _
  have hnot : ¬ (UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
      UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩) := by
    intro hboth
    apply hdead
    exact ⟨(deriv_snoc_underPrefix_iff_parent π hpj u1 a).mp hboth.1,
      (deriv_snoc_underPrefix_iff_parent (0 : Space q.val) hqle u2 b).mp hboth.2⟩
  exact dif_neg (t := fun _ => jet a b) (e := fun _ => (0 : ℂ)) hnot

/-- On a live parent, every snoc lies under the same prefixes, so the indicator is the summand. -/
private theorem deriv_live_parent_snoc_sum_open
    (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (left right : Finset ℝ) (u1 u2 : Space j.val)
    (hlive : UnderPrefix p π ⟨j.castSucc, u1⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, u2⟩)
    (jet : ℝ → ℝ → ℂ) :
    (∑ a ∈ left, ∑ b ∈ right,
      if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
          UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then jet a b else 0) =
      ∑ a ∈ left, ∑ b ∈ right, jet a b := by
  have hqle : q.val ≤ j.val := Nat.le_of_lt hqj
  have hpj : p.val ≤ j.val := Nat.le_trans hq hqle
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  have hpos : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
      UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ :=
    ⟨(deriv_snoc_underPrefix_iff_parent π hpj u1 a).mpr hlive.1,
      (deriv_snoc_underPrefix_iff_parent (0 : Space q.val) hqle u2 b).mpr hlive.2⟩
  exact dif_pos (t := fun _ => jet a b) (e := fun _ => (0 : ℂ)) hpos

/-- The parent coordinate of a snoc, read before the last place, is the parent value. -/
private theorem deriv_snoc_init_parent_coord
    (j q : Fin m) (hqj : q.val < j.val) (u1 : Space j.val) (a : ℝ) :
    Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ = u1 ⟨q.val, hqj⟩ := by
  have hbase : (Fin.snoc u1 a : Space (j.val + 1)) (Fin.castSucc ⟨q.val, hqj⟩) =
      u1 ⟨q.val, hqj⟩ := by
    rw [Fin.snoc_castSucc]
  exact hbase

/-- On one parent fiber point, the output indicator of the snoc dite is the parent
coordinate times the open summand when that parent is live, and zero when it is not. -/
private theorem deriv_parent_point_snoc_indicator
    (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (left right : Finset ℝ) (u1 u2 : Space j.val) (output : Finset ℝ)
    (conv : ℝ → ℝ → ℂ) :
    (∑ a ∈ left, ∑ b ∈ right,
      if a + b ∈ output then
        (if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then
          ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            conv a b
        else 0)
      else 0) =
      if hlive : UnderPrefix p π ⟨j.castSucc, u1⟩ ∧
          UnderPrefix q 0 ⟨j.castSucc, u2⟩ then
        ∑ a ∈ left, ∑ b ∈ right,
          if a + b ∈ output then
            ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b
          else 0
      else 0 := by
  classical
  let jet : ℝ → ℝ → ℂ := fun a b =>
    if a + b ∈ output then
      ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b
    else 0
  have hswap (a b : ℝ) :
      (if a + b ∈ output then
        (if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then
          ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            conv a b
        else 0)
      else 0) =
        (if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then jet a b else 0) := by
    dsimp only [jet]
    let coeff : ℂ :=
      ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ)
    let branch : Prop :=
      UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
        UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩
    by_cases hmem : a + b ∈ output
    · by_cases hboth : branch
      · have hL :
            (if a + b ∈ output then
              (if hboth : branch then coeff * conv a b else 0) else 0) =
              coeff * conv a b :=
          (if_pos hmem).trans
            (dif_pos (t := fun _ => coeff * conv a b) (e := fun _ => (0 : ℂ)) hboth)
        have hR :
            (if hboth : branch then
              (if a + b ∈ output then coeff * conv a b else 0) else 0) =
              coeff * conv a b :=
          (dif_pos (t := fun _ => (if a + b ∈ output then coeff * conv a b else 0))
            (e := fun _ => (0 : ℂ)) hboth).trans (if_pos hmem)
        exact hL.trans hR.symm
      · have hL :
            (if a + b ∈ output then
              (if hboth : branch then coeff * conv a b else 0) else 0) = 0 :=
          (if_pos hmem).trans
            (dif_neg (t := fun _ => coeff * conv a b) (e := fun _ => (0 : ℂ)) hboth)
        have hR :
            (if hboth : branch then
              (if a + b ∈ output then coeff * conv a b else 0) else 0) = 0 :=
          dif_neg (t := fun _ => (if a + b ∈ output then coeff * conv a b else 0))
            (e := fun _ => (0 : ℂ)) hboth
        exact hL.trans hR.symm
    · by_cases hboth : branch
      · have hL :
            (if a + b ∈ output then
              (if hboth : branch then coeff * conv a b else 0) else 0) = 0 :=
          if_neg hmem
        have hR :
            (if hboth : branch then
              (if a + b ∈ output then coeff * conv a b else 0) else 0) = 0 :=
          (dif_pos (t := fun _ => (if a + b ∈ output then coeff * conv a b else 0))
            (e := fun _ => (0 : ℂ)) hboth).trans (if_neg hmem)
        exact hL.trans hR.symm
      · have hL :
            (if a + b ∈ output then
              (if hboth : branch then coeff * conv a b else 0) else 0) = 0 :=
          if_neg hmem
        have hR :
            (if hboth : branch then
              (if a + b ∈ output then coeff * conv a b else 0) else 0) = 0 :=
          dif_neg (t := fun _ => (if a + b ∈ output then coeff * conv a b else 0))
            (e := fun _ => (0 : ℂ)) hboth
        exact hL.trans hR.symm
  have hsame :
      (∑ a ∈ left, ∑ b ∈ right,
        if a + b ∈ output then
          (if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
              UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then
            ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
              conv a b
          else 0)
        else 0) =
        ∑ a ∈ left, ∑ b ∈ right,
          if hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc u1 a⟩ ∧
              UnderPrefix q 0 ⟨nextLevel j, Fin.snoc u2 b⟩ then jet a b else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact hswap a b
  by_cases hlive : UnderPrefix p π ⟨j.castSucc, u1⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, u2⟩
  · have houter :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u2⟩ then
          ∑ a ∈ left, ∑ b ∈ right,
            if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0
        else 0) =
          ∑ a ∈ left, ∑ b ∈ right,
            if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0 :=
      dif_pos (t := fun _ =>
        ∑ a ∈ left, ∑ b ∈ right,
          if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0)
        (e := fun _ => (0 : ℂ)) hlive
    have hopen := deriv_live_parent_snoc_sum_open j q hq hqj left right u1 u2 hlive jet
    have hcoordSum :
        (∑ a ∈ left, ∑ b ∈ right, jet a b) =
          ∑ a ∈ left, ∑ b ∈ right,
            if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [jet]
      by_cases hmem : a + b ∈ output
      · have hL :
            (if a + b ∈ output then
              ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                conv a b else 0) =
              ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                conv a b := if_pos hmem
        have hR :
            (if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0) =
              ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b := if_pos hmem
        have hcoeff :
            ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) =
              ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) :=
          congrArg (fun r : ℝ => (r : ℂ)) (deriv_snoc_init_parent_coord j q hqj u1 a)
        exact hL.trans ((congrArg (fun c : ℂ => c * conv a b) hcoeff).trans hR.symm)
      · have hL :
            (if a + b ∈ output then
              ((Fin.init (Fin.snoc u1 a : Space (j.val + 1)) ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                conv a b else 0) = 0 := if_neg hmem
        have hR :
            (if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0) = 0 :=
          if_neg hmem
        exact hL.trans hR.symm
    exact (hsame.trans (hopen.trans hcoordSum)).trans houter.symm
  · have houter :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u2⟩ then
          ∑ a ∈ left, ∑ b ∈ right,
            if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0
        else 0) = 0 :=
      dif_neg (t := fun _ =>
        ∑ a ∈ left, ∑ b ∈ right,
          if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * conv a b else 0)
        (e := fun _ => (0 : ℂ)) hlive
    have hdead := deriv_dead_parent_snoc_sum_zero j q hq hqj left right u1 u2 hlive jet
    exact (hsame.trans hdead).trans houter.symm

set_option maxHeartbeats 2000000 in
/-- One earlier band is the live parent coordinate times the open source-factor convolutions. -/
private theorem deriv_earlier_band_live_parent_sum
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ τ.terms,
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
        if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
          ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight e)
              (derivTransition_wordConvolution
                (fun w => (L.raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                (fun w => ((Ls q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
              word
        else 0) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
              (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
                sign j u.val.2) + 1)).terms,
            ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
                (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
              if a + b ∈ τ.terms then
                ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                  derivTransition_wordConvolution (weight (a + b))
                    (derivTransition_wordConvolution
                      (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u.val.1 a⟩).jet w z)
                      (fun w =>
                        ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u.val.2 b⟩).jet w z))
                    word
              else 0
        else 0 := by
  refine (deriv_earlier_band_source_pairs T slot σ L Ls j q hq hqj α M τ hτ
    weight word z).trans ?_
  apply Finset.sum_congr rfl
  intro u _
  exact deriv_parent_point_snoc_indicator j q hq hqj
    (sourcePrefixTruncation T.atlas.tree sign j u.val.1
      (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
        sign j u.val.2) + 1)).terms
    (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
      (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms
    u.val.1 u.val.2 τ.terms
    (fun a b =>
      derivTransition_wordConvolution (weight (a + b))
        (derivTransition_wordConvolution
          (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u.val.1 a⟩).jet w z)
          (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u.val.2 b⟩).jet w z))
        word)

/-- A snoc-label convolution is the same convolution at the child packet label. -/
private theorem deriv_snoc_pair_convolution_child
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j q : Fin m) (hq : p ≤ q)
    (u1 u2 : Space j.val) (exL exR : ℝ)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
      (derivTransition_wordConvolution
        (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 exL⟩).jet w z)
        (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u2 exR⟩).jet w z))
      word =
    derivTransition_wordConvolution weight
      (derivTransition_wordConvolution
        (fun w => (L.raw sign (PacketLabel.child j u1 exL)).jet w z)
        (fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 exR)).jet w z))
      word := by
  have hlabL : PacketLabel.child j u1 exL = ⟨nextLevel j, Fin.snoc u1 exL⟩ :=
    Sigma.ext rfl (heq_of_eq rfl)
  have hlabR : PacketLabel.child j u2 exR = ⟨nextLevel j, Fin.snoc u2 exR⟩ :=
    Sigma.ext rfl (heq_of_eq rfl)
  have hfunL :
      (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 exL⟩).jet w z) =
        fun w => (L.raw sign (PacketLabel.child j u1 exL)).jet w z := by
    funext w
    exact congrArg (fun lab : PacketLabel m => (L.raw sign lab).jet w z) hlabL.symm
  have hfunR :
      (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u2 exR⟩).jet w z) =
        fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 exR)).jet w z := by
    funext w
    exact congrArg (fun lab : PacketLabel m => ((Ls q hq).raw sign lab).jet w z) hlabR.symm
  have hinner :
      derivTransition_wordConvolution
        (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 exL⟩).jet w z)
        (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u2 exR⟩).jet w z) =
      derivTransition_wordConvolution
        (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 exL⟩).jet w z)
        (fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 exR)).jet w z) :=
    congrArg (fun g =>
      derivTransition_wordConvolution
        (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 exL⟩).jet w z) g) hfunR
  have hinner' :
      derivTransition_wordConvolution
        (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 exL⟩).jet w z)
        (fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 exR)).jet w z) =
      derivTransition_wordConvolution
        (fun w => (L.raw sign (PacketLabel.child j u1 exL)).jet w z)
        (fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 exR)).jet w z) :=
    congrArg (fun f =>
      derivTransition_wordConvolution f
        (fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 exR)).jet w z)) hfunL
  exact congrArg (fun f => derivTransition_wordConvolution weight f word)
    (hinner.trans hinner')

/-- Replacing snoc labels by child labels does not change a source-factor pair sum. -/
private theorem deriv_source_pair_sum_child_labels
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (left right : Finset ℝ) (u1 u2 : Space j.val) (output : Finset ℝ)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ a ∈ left, ∑ b ∈ right,
      if a + b ∈ output then
        ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          derivTransition_wordConvolution (weight (a + b))
            (derivTransition_wordConvolution
              (fun w => (L.raw sign ⟨nextLevel j, Fin.snoc u1 a⟩).jet w z)
              (fun w => ((Ls q hq).raw sign ⟨nextLevel j, Fin.snoc u2 b⟩).jet w z))
            word
      else 0) =
      ∑ a ∈ left, ∑ b ∈ right,
        if a + b ∈ output then
          ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight (a + b))
              (derivTransition_wordConvolution
                (fun w => (L.raw sign (PacketLabel.child j u1 a)).jet w z)
                (fun w => ((Ls q hq).raw sign (PacketLabel.child j u2 b)).jet w z))
              word
        else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg
    (fun t => if a + b ∈ output then ((u1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * t else 0)
    (deriv_snoc_pair_convolution_child T slot σ L Ls j q hq u1 u2 a b
      (weight (a + b)) word z)

set_option maxHeartbeats 2000000 in
/-- On a live parent, the open source-factor convolutions are the factor-truncation
sum at the child labels. -/
private theorem deriv_live_point_retained_convolution
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (pr : Space j.val × Space j.val)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨sign, j, pr.1,
        lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hq).atlas A E (fun i => Ls i q hq)
      ⟨sign, j, pr.2,
        lowBudget M (childLowerBound T.atlas.tree sign j pr.1)⟩ Hs Ks)
    (i : ι)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j pr.1
        (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
          sign j pr.2) + 1)).terms,
      ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
          (max 0 M - min 0 (childLowerBound T.atlas.tree sign j pr.1) + 1)).terms,
        if a + b ∈ τ.terms then
          ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight (a + b))
              (derivTransition_wordConvolution
                (fun w => ((L i).raw sign ⟨nextLevel j, Fin.snoc pr.1 a⟩).jet w z)
                (fun w => ((Ls i q hq).raw sign ⟨nextLevel j, Fin.snoc pr.2 b⟩).jet w z))
              word
        else 0) =
      ∑ a ∈ tr.truncation.terms, ∑ b ∈ trs.truncation.terms,
        if a + b ∈ τ.terms then
          ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight (a + b))
              (derivTransition_wordConvolution
                (fun w => ((L i).raw sign (PacketLabel.child j pr.1 a)).jet w z)
                (fun w => ((Ls i q hq).raw sign (PacketLabel.child j pr.2 b)).jet w z))
              word
        else 0 := by
  have hlabels := deriv_source_pair_sum_child_labels T slot σ (L i) (fun q h => Ls i q h)
    (sign := sign) j q hq hqj
    (sourcePrefixTruncation T.atlas.tree sign j pr.1
      (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
        sign j pr.2) + 1)).terms
    (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j pr.2
      (max 0 M - min 0 (childLowerBound T.atlas.tree sign j pr.1) + 1)).terms
    pr.1 pr.2 τ.terms weight word z
  have hswap := deriv_live_parent_indicator_swap T slot σ R L Ls (sign := sign) j q hq α M τ hτ pr
    H K tr Hs Ks trs
    (fun a b =>
      ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
        derivTransition_wordConvolution (weight (a + b))
          (derivTransition_wordConvolution
            (fun w => ((L i).raw sign (PacketLabel.child j pr.1 a)).jet w z)
            (fun w => ((Ls i q hq).raw sign (PacketLabel.child j pr.2 b)).jet w z))
          word)
  dsimp only [lowBudget] at hswap
  exact hlabels.trans hswap

set_option maxHeartbeats 2000000 in
/-- On the parent fiber, the live source-factor convolutions are the factor-truncation
sums at the child labels. A parent off the prefix contributes zero. -/
private theorem deriv_live_fiber_retained_convolution
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
      (hpref : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨sign, j, pr.1,
          lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
      (_hpref : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hq).atlas A E (fun i => Ls i q hq)
        ⟨sign, j, pr.2,
          lowBudget M (childLowerBound T.atlas.tree sign j pr.1)⟩ Hs Ks)
    (i : ι)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ u : RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
      if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
          UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
        ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
            (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
              sign j u.val.2) + 1)).terms,
          ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
              (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
            if a + b ∈ τ.terms then
              ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                derivTransition_wordConvolution (weight (a + b))
                  (derivTransition_wordConvolution
                    (fun w => ((L i).raw sign ⟨nextLevel j, Fin.snoc u.val.1 a⟩).jet w z)
                    (fun w =>
                      ((Ls i q hq).raw sign ⟨nextLevel j, Fin.snoc u.val.2 b⟩).jet w z))
                  word
            else 0
      else 0) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          ∑ a ∈ (trAt u.val u.property hlive.1 hlive.2).truncation.terms,
            ∑ b ∈ (trsAt u.val u.property hlive.1 hlive.2).truncation.terms,
              if a + b ∈ τ.terms then
                ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                  derivTransition_wordConvolution (weight (a + b))
                    (derivTransition_wordConvolution
                      (fun w =>
                        ((L i).raw sign (PacketLabel.child j u.val.1 a)).jet w z)
                      (fun w =>
                        ((Ls i q hq).raw sign (PacketLabel.child j u.val.2 b)).jet w z))
                    word
              else 0
        else 0 := by
  classical
  let Fiber :=
    RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α
  let sourceAt (u : Fiber) : ℂ :=
    ∑ a ∈ (sourcePrefixTruncation T.atlas.tree sign j u.val.1
        (max 0 M - min 0 (childLowerBound (symAtlas T.atlas σ q).tree
          sign j u.val.2) + 1)).terms,
      ∑ b ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree sign j u.val.2
          (max 0 M - min 0 (childLowerBound T.atlas.tree sign j u.val.1) + 1)).terms,
        if a + b ∈ τ.terms then
          ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight (a + b))
              (derivTransition_wordConvolution
                (fun w => ((L i).raw sign ⟨nextLevel j, Fin.snoc u.val.1 a⟩).jet w z)
                (fun w =>
                  ((Ls i q hq).raw sign ⟨nextLevel j, Fin.snoc u.val.2 b⟩).jet w z))
              word
        else 0
  let truncAt (u : Fiber)
      (h : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
        UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩) : ℂ :=
    ∑ a ∈ (trAt u.val u.property h.1 h.2).truncation.terms,
      ∑ b ∈ (trsAt u.val u.property h.1 h.2).truncation.terms,
        if a + b ∈ τ.terms then
          ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight (a + b))
              (derivTransition_wordConvolution
                (fun w => ((L i).raw sign (PacketLabel.child j u.val.1 a)).jet w z)
                (fun w =>
                  ((Ls i q hq).raw sign (PacketLabel.child j u.val.2 b)).jet w z))
              word
        else 0
  suffices hmain :
      (∑ u : Fiber,
        if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          sourceAt u
        else 0) =
        ∑ u : Fiber,
          if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
              UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
            truncAt u hlive
          else 0 by
    dsimp only [Fiber, sourceAt, truncAt] at hmain
    exact hmain
  apply Finset.sum_congr rfl
  intro u _
  by_cases hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
      UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩
  · have hopen :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          sourceAt u else 0) = sourceAt u :=
      dif_pos (t := fun _ => sourceAt u) (e := fun _ => (0 : ℂ)) hlive
    have hpt := deriv_live_point_retained_convolution T slot σ R L Ls (sign := sign)
      j q hq hqj α M τ hτ u.val H K (trAt u.val u.property hlive.1 hlive.2)
      Hs Ks (trsAt u.val u.property hlive.1 hlive.2) i weight word z
    have htrunc :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          truncAt u hlive else 0) = truncAt u hlive :=
      dif_pos (t := fun h => truncAt u h) (e := fun _ => (0 : ℂ)) hlive
    exact hopen.trans (hpt.trans htrunc.symm)
  · have hdeadL :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          sourceAt u else 0) = 0 :=
      dif_neg (t := fun _ => sourceAt u) (e := fun _ => (0 : ℂ)) hlive
    have hdeadR :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          truncAt u hlive else 0) = 0 :=
      dif_neg (t := fun h => truncAt u h) (e := fun _ => (0 : ℂ)) hlive
    exact hdeadL.trans hdeadR.symm

set_option maxHeartbeats 2000000 in
/-- One earlier band of the output children is the parent fiber's retained
factor convolutions. -/
private theorem deriv_earlier_band_retained_convolution
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
      (hpref : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨sign, j, pr.1,
          lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
      (_hpref : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hq).atlas A E (fun i => Ls i q hq)
        ⟨sign, j, pr.2,
          lowBudget M (childLowerBound T.atlas.tree sign j pr.1)⟩ Hs Ks)
    (i : ι)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ τ.terms,
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
        if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
          ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight e)
              (derivTransition_wordConvolution
                (fun w => ((L i).raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                (fun w => ((Ls i q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
              word
        else 0) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          ∑ a ∈ (trAt u.val u.property hlive.1 hlive.2).truncation.terms,
            ∑ b ∈ (trsAt u.val u.property hlive.1 hlive.2).truncation.terms,
              if a + b ∈ τ.terms then
                ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
                  derivTransition_wordConvolution (weight (a + b))
                    (derivTransition_wordConvolution
                      (fun w =>
                        ((L i).raw sign (PacketLabel.child j u.val.1 a)).jet w z)
                      (fun w =>
                        ((Ls i q hq).raw sign (PacketLabel.child j u.val.2 b)).jet w z))
                    word
              else 0
        else 0 := by
  exact (deriv_earlier_band_live_parent_sum T slot σ (L i) (fun q h => Ls i q h)
      (sign := sign) j q hq hqj α M τ hτ weight word z).trans
    (deriv_live_fiber_retained_convolution T slot σ R L Ls (sign := sign)
      j q hq hqj α M τ hτ H K trAt Hs Ks trsAt i weight word z)

/-- A constant factors out of a double sum whose summand is an indicator. -/
private theorem deriv_indicator_double_sum_factor
    (left right output : Finset ℝ) (c : ℂ) (f : ℝ → ℝ → ℂ) :
    (∑ a ∈ left, ∑ b ∈ right, if a + b ∈ output then c * f a b else 0) =
      c * ∑ a ∈ left, ∑ b ∈ right, if a + b ∈ output then f a b else 0 := by
  classical
  have hpt (a b : ℝ) :
      (if a + b ∈ output then c * f a b else 0) =
        c * (if a + b ∈ output then f a b else 0) := by
    by_cases h : a + b ∈ output
    · have hL : (if a + b ∈ output then c * f a b else 0) = c * f a b := if_pos h
      have hR : (if a + b ∈ output then f a b else 0) = f a b := if_pos h
      exact hL.trans (congrArg (fun t => c * t) hR).symm
    · have hL : (if a + b ∈ output then c * f a b else 0) = 0 := if_neg h
      have hR : (if a + b ∈ output then f a b else 0) = 0 := if_neg h
      exact hL.trans ((congrArg (fun t => c * t) hR).trans (mul_zero c)).symm
  have hinner (a : ℝ) :
      (∑ b ∈ right, if a + b ∈ output then c * f a b else 0) =
        c * ∑ b ∈ right, if a + b ∈ output then f a b else 0 := by
    refine (Finset.sum_congr rfl (fun b _ => hpt a b)).trans
      (Finset.mul_sum right (fun b => if a + b ∈ output then f a b else 0) c).symm
  refine (Finset.sum_congr rfl (fun a _ => hinner a)).trans
    (Finset.mul_sum left
      (fun a => ∑ b ∈ right, if a + b ∈ output then f a b else 0) c).symm

set_option maxHeartbeats 2000000 in
/-- The parent coordinate factors out of one earlier band's retained convolutions. -/
private theorem deriv_earlier_band_retained_scaled
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {sign : Bool} (j q : Fin m) (hq : p ≤ q) (hqj : q.val < j.val)
    (α : Space j.val) (M : ℝ)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree sign j α M)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
      (hpref : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨sign, j, pr.1,
          lowBudget M (childLowerBound (symAtlas T.atlas σ q).tree sign j pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
      (_hpref : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hq).atlas A E (fun i => Ls i q hq)
        ⟨sign, j, pr.2,
          lowBudget M (childLowerBound T.atlas.tree sign j pr.1)⟩ Hs Ks)
    (i : ι)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ τ.terms,
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign (nextLevel j) (Fin.snoc α e),
        if hboth : UnderPrefix p π ⟨nextLevel j, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨nextLevel j, u.val.2⟩ then
          ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution (weight e)
              (derivTransition_wordConvolution
                (fun w => ((L i).raw sign ⟨nextLevel j, u.val.1⟩).jet w z)
                (fun w => ((Ls i q hq).raw sign ⟨nextLevel j, u.val.2⟩).jet w z))
              word
        else 0) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ∑ a ∈ (trAt u.val u.property hlive.1 hlive.2).truncation.terms,
              ∑ b ∈ (trsAt u.val u.property hlive.1 hlive.2).truncation.terms,
                if a + b ∈ τ.terms then
                  derivTransition_wordConvolution (weight (a + b))
                    (derivTransition_wordConvolution
                      (fun w =>
                        ((L i).raw sign (PacketLabel.child j u.val.1 a)).jet w z)
                      (fun w =>
                        ((Ls i q hq).raw sign (PacketLabel.child j u.val.2 b)).jet w z))
                    word
                else 0
        else 0 := by
  refine (deriv_earlier_band_retained_convolution T slot σ R L Ls (sign := sign)
      j q hq hqj α M τ hτ H K trAt Hs Ks trsAt i weight word z).trans ?_
  classical
  let Fiber :=
    RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α
  let jet (u : Fiber) : ℝ → ℝ → ℂ := fun a b =>
    derivTransition_wordConvolution (weight (a + b))
      (derivTransition_wordConvolution
        (fun w => ((L i).raw sign (PacketLabel.child j u.val.1 a)).jet w z)
        (fun w => ((Ls i q hq).raw sign (PacketLabel.child j u.val.2 b)).jet w z))
      word
  let coeff (u : Fiber) : ℂ := ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  let inside (u : Fiber)
      (h : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
        UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩) : ℂ :=
    ∑ a ∈ (trAt u.val u.property h.1 h.2).truncation.terms,
      ∑ b ∈ (trsAt u.val u.property h.1 h.2).truncation.terms,
        if a + b ∈ τ.terms then coeff u * jet u a b else 0
  let outside (u : Fiber)
      (h : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
        UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩) : ℂ :=
    coeff u *
      ∑ a ∈ (trAt u.val u.property h.1 h.2).truncation.terms,
        ∑ b ∈ (trsAt u.val u.property h.1 h.2).truncation.terms,
          if a + b ∈ τ.terms then jet u a b else 0
  suffices hmain :
      (∑ u : Fiber,
        if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          inside u hlive
        else 0) =
        ∑ u : Fiber,
          if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
              UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
            outside u hlive
          else 0 by
    dsimp only [Fiber, jet, coeff, inside, outside] at hmain
    exact hmain
  apply Finset.sum_congr rfl
  intro u _
  by_cases hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
      UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩
  · have hopen :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          inside u hlive else 0) = inside u hlive :=
      dif_pos (t := fun h => inside u h) (e := fun _ => (0 : ℂ)) hlive
    have hfact := deriv_indicator_double_sum_factor
      (trAt u.val u.property hlive.1 hlive.2).truncation.terms
      (trsAt u.val u.property hlive.1 hlive.2).truncation.terms
      τ.terms (coeff u) (jet u)
    have hscale :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          outside u hlive else 0) = outside u hlive :=
      dif_pos (t := fun h => outside u h) (e := fun _ => (0 : ℂ)) hlive
    exact hopen.trans (hfact.trans hscale.symm)
  · have hdeadL :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          inside u hlive else 0) = 0 :=
      dif_neg (t := fun h => inside u h) (e := fun _ => (0 : ℂ)) hlive
    have hdeadR :
        (if hlive : UnderPrefix p π ⟨j.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨j.castSucc, u.val.2⟩ then
          outside u hlive else 0) = 0 :=
      dif_neg (t := fun h => outside u h) (e := fun _ => (0 : ℂ)) hlive
    exact hdeadL.trans hdeadR.symm

set_option maxHeartbeats 2000000 in
/-- One earlier band of the output children is the retained pair sum subtracted
from that parent band. -/
private theorem deriv_earlier_band_eq_retained_pairs
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) {q : Fin m} (hpq : p ≤ q) (hqj : q.val < t.band.val)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun i => Ls i q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ τ.terms,
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign (nextLevel t.band)
          (Fin.snoc t.prefixValues e),
        if hboth : UnderPrefix p π ⟨nextLevel t.band, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨nextLevel t.band, u.val.2⟩ then
          ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            derivTransition_wordConvolution
              (fun w => transitionWeightJet (E i) t.sign t.band e w z)
              (derivTransition_wordConvolution
                (fun w => ((L i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet w z)
                (fun w => ((Ls i q hpq).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet w z))
              word
        else 0) =
      ∑ u : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign t.band.castSucc
          t.prefixValues,
        if hlive : UnderPrefix p π ⟨t.band.castSucc, u.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, u.val.2⟩ then
          ((u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ∑ a ∈ (trAt u.val u.property hlive.1 hlive.2).truncation.terms,
              ∑ c ∈ (trsAt u.val u.property hlive.1 hlive.2).truncation.terms,
                if a + c ∈ τ.terms then
                  ((wordSplits word).map fun uv =>
                    transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
                      ((wordSplits uv.2).map fun vw =>
                        ((L i).raw t.sign
                          (PacketLabel.child t.band u.val.1 a)).jet vw.1 z *
                          ((Ls i q hpq).raw t.sign
                            (PacketLabel.child t.band u.val.2 c)).jet vw.2 z).sum).sum
                else 0
        else 0 := by
  exact deriv_earlier_band_retained_scaled T slot σ R L Ls (sign := t.sign)
    t.band q hpq hqj t.prefixValues t.budget τ hτ H K trAt Hs Ks trsAt i
    (fun e w => transitionWeightJet (E i) t.sign t.band e w z) word z

private theorem deriv_decide_eq_true {P : Prop} [Decidable P] (h : P) : decide P = true := by
  cases hP : decide P with
  | true => rfl
  | false => exact absurd h (of_decide_eq_false hP)

private theorem deriv_decide_ne_true {P : Prop} [Decidable P] (h : ¬ P) : ¬ decide P = true :=
  fun ht => h (of_decide_eq_true ht)

/-- On a duplicate-free list, the filter at one band is that band or nothing. -/
private theorem deriv_nodup_eq_filter_sum
    (xs : List (Fin m)) (j : Fin m) (f : Fin m → ℂ) (hxs : xs.Nodup) :
    ((xs.filter fun q => decide (q = j)).map f).sum = if j ∈ xs then f j else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have hxs' := List.nodup_cons.mp hxs
      have ih' := ih hxs'.2
      by_cases h : a = j
      · rw [List.filter_cons_of_pos (p := fun q : Fin m => decide (q = j))
            (deriv_decide_eq_true h),
          List.map_cons, List.sum_cons, ih']
        have hnot : j ∉ xs := by
          intro hj
          exact hxs'.1 (h ▸ hj)
        simp [hnot, List.mem_cons, h]
      · rw [List.filter_cons_of_neg (p := fun q : Fin m => decide (q = j))
            (deriv_decide_ne_true h), ih']
        have hor : (j = a ∨ j ∈ xs) ↔ j ∈ xs := or_iff_right (Ne.symm h)
        simp [hor]

/-- The bands of a child label are the parent's bands together with the transition band. -/
private theorem deriv_child_band_sum_split
    (j : Fin m) (μ : Space (nextLevel j).val) (ν : Space j.val) (f : Fin m → ℂ) :
    ((dBandsAt (p := p) ⟨nextLevel j, μ⟩).map f).sum =
      (if p ≤ j then f j else 0) +
        ((dBandsAt (p := p) ⟨j.castSucc, ν⟩).map f).sum := by
  unfold dBandsAt
  have hpart (xs : List (Fin m)) :
      ((xs.filter fun q => decide (q.val < (nextLevel j).val)).map f).sum =
        ((xs.filter fun q => decide (q.val < (j.castSucc).val)).map f).sum +
          ((xs.filter fun q => decide (q = j)).map f).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
        by_cases hlt : a.val < j.val
        · have hne : a ≠ j := by
            intro heq
            subst heq
            exact lt_irrefl _ hlt
          rw [List.filter_cons_of_pos (p := fun q : Fin m => decide (q.val < (nextLevel j).val))
                (deriv_decide_eq_true (show a.val < (nextLevel j).val from Nat.lt_succ_of_lt hlt)),
              List.filter_cons_of_pos (p := fun q : Fin m => decide (q.val < (j.castSucc).val))
                (deriv_decide_eq_true (show a.val < (j.castSucc).val from hlt)),
              List.filter_cons_of_neg (p := fun q : Fin m => decide (q = j))
                (deriv_decide_ne_true hne),
              List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
          ring
        · by_cases heq : a = j
          · have hchild : a.val < (nextLevel j).val := by
              rw [heq]
              exact Nat.lt_succ_self _
            have hparent : ¬ a.val < (j.castSucc).val := by
              rw [heq]
              exact lt_irrefl _
            rw [List.filter_cons_of_pos (p := fun q : Fin m => decide (q.val < (nextLevel j).val))
                  (deriv_decide_eq_true hchild),
                List.filter_cons_of_neg (p := fun q : Fin m => decide (q.val < (j.castSucc).val))
                  (deriv_decide_ne_true hparent),
                List.filter_cons_of_pos (p := fun q : Fin m => decide (q = j))
                  (deriv_decide_eq_true heq),
                List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
            abel
          · have hnotChild : ¬ a.val < (nextLevel j).val := by
              intro h
              have hltSucc : a.val < j.val + 1 := h
              have hle : a.val ≤ j.val := Nat.lt_succ_iff.mp hltSucc
              exact heq (Fin.ext (le_antisymm hle (le_of_not_gt hlt)))
            rw [List.filter_cons_of_neg (p := fun q : Fin m => decide (q.val < (nextLevel j).val))
                  (deriv_decide_ne_true hnotChild),
                List.filter_cons_of_neg (p := fun q : Fin m => decide (q.val < (j.castSucc).val))
                  (deriv_decide_ne_true (show ¬ a.val < (j.castSucc).val from hlt)),
                List.filter_cons_of_neg (p := fun q : Fin m => decide (q = j))
                  (deriv_decide_ne_true heq),
                ih]
  have hself := deriv_nodup_eq_filter_sum (bandsFrom p).toList j f (Finset.nodup_toList _)
  have hmem : j ∈ (bandsFrom p).toList ↔ p ≤ j := by
    rw [Finset.mem_toList]
    simp [bandsFrom]
  have hsum := hpart (bandsFrom p).toList
  have hif :
      (if j ∈ (bandsFrom p).toList then f j else 0) = if p ≤ j then f j else 0 := by
    simp [hmem]
  calc
    _ = (((bandsFrom p).toList.filter fun q => decide (q.val < (j.castSucc).val)).map f).sum +
          (((bandsFrom p).toList.filter fun q => decide (q = j)).map f).sum := hsum
    _ = (((bandsFrom p).toList.filter fun q => decide (q.val < (j.castSucc).val)).map f).sum +
          (if j ∈ (bandsFrom p).toList then f j else 0) := by rw [hself]
    _ = (((bandsFrom p).toList.filter fun q => decide (q.val < (j.castSucc).val)).map f).sum +
          (if p ≤ j then f j else 0) := by rw [hif]
    _ = _ := by abel

set_option maxHeartbeats 2000000 in
/-- The mixed jet of one output child splits into its own band and the earlier bands. -/
private theorem deriv_child_mixed_convolution_split
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j) (α : Space j.val) (e : ℝ)
    (weight : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    derivTransition_wordConvolution weight
        (fun v => ((dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩).map fun q =>
          dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word =
      derivTransition_wordConvolution weight
          (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z) word +
        derivTransition_wordConvolution weight
          (fun v => ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
            dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word := by
  let bandJet (q : Fin m) (v : List (ComplexDerivativeSlot (n + k))) : ℂ :=
    dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z
  have hlist := derivTransition_wordConvolution_list_sum
    (dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩) weight bandJet word
  have hsplit := deriv_child_band_sum_split (p := p) j (Fin.snoc α e) α
    (fun q => derivTransition_wordConvolution weight (bandJet q) word)
  have hself :
      (if p ≤ j then derivTransition_wordConvolution weight (bandJet j) word else 0) =
        derivTransition_wordConvolution weight (bandJet j) word := by
    rw [if_pos hp]
  have hearlier := (derivTransition_wordConvolution_list_sum
    (dBandsAt (p := p) ⟨j.castSucc, α⟩) weight bandJet word).symm
  calc
    _ = ((dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩).map
          (fun q => derivTransition_wordConvolution weight (bandJet q) word)).sum := by
      simpa [bandJet] using hlist
    _ = derivTransition_wordConvolution weight (bandJet j) word +
          ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map
            (fun q => derivTransition_wordConvolution weight (bandJet q) word)).sum := by
      rw [hsplit, hself]
    _ = _ := by
      simpa [bandJet] using hearlier

section

local instance {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val} :
    DecidableEq (RawProductIndex A B sign d μ) := Classical.decEq _

set_option maxHeartbeats 2000000 in
/-- Summing the self-band split over the output truncation cancels its retained index sum
against the fiber pair sum. The omitted pairs and the fiber complement remain. -/
private theorem deriv_self_band_fiber_cancel
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j) (α : Space j.val)
    (tailTerms symTerms output : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hql : j.val < (nextLevel j).val)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z)
          word) +
      (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then
          derivTransition_wordConvolution (weight (c + s))
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
        else 0) =
      (∑ c : tailTerms, ∑ s ∈ symTerms,
        derivTransition_wordConvolution (weight (c.val + s))
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            (Fin.snoc α c.val) (Fin.snoc (0 : Space j.val) s) v z) word) +
      ∑ e ∈ output,
        ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
            (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
            (Fin.snoc α e))) \
          derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
            hparent htail hsym,
          derivTransition_wordConvolution (weight e)
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              idx.val.1 idx.val.2 v z) word := by
  classical
  let selfSum : ℂ :=
    ∑ e ∈ output,
      derivTransition_wordConvolution (weight e)
        (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z) word
  let indexSum : ℂ :=
    ∑ e ∈ output,
      ∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
          hparent htail hsym,
        derivTransition_wordConvolution (weight e)
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word
  let complement : ℂ :=
    ∑ e ∈ output,
      ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
          (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
          (Fin.snoc α e))) \
        derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
          hparent htail hsym,
        derivTransition_wordConvolution (weight e)
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word
  let omitted : ℂ :=
    ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
      if c + s ∉ output then
        derivTransition_wordConvolution (weight (c + s))
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
      else 0
  let pairSum : ℂ :=
    ∑ c : tailTerms, ∑ s ∈ symTerms,
      derivTransition_wordConvolution (weight (c.val + s))
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c.val) (Fin.snoc (0 : Space j.val) s) v z) word
  have hself : selfSum = indexSum + complement := by
    unfold selfSum indexSum complement
    calc
      _ = ∑ e ∈ output,
            ((∑ idx ∈ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
                hparent htail hsym,
              derivTransition_wordConvolution (weight e)
                (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
                  idx.val.1 idx.val.2 v z) word) +
            ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
                (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
                (Fin.snoc α e))) \
              derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
                hparent htail hsym,
              derivTransition_wordConvolution (weight e)
                (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
                  idx.val.1 idx.val.2 v z) word) := by
          apply Finset.sum_congr rfl
          intro e _
          exact deriv_self_band_exponent_split T slot σ L Ls j hp α tailTerms symTerms
            hparent htail hsym e hql (weight e) word z
      _ = _ := Finset.sum_add_distrib
  have hpair : pairSum = indexSum + omitted := by
    simpa [pairSum, indexSum, omitted] using
      (deriv_subtype_retained_pair_convolution_split T slot σ L Ls j hp α
        tailTerms symTerms output hparent htail hsym hql weight word z)
  have hgoal : selfSum + omitted = pairSum + complement := by
    rw [hself, hpair]
    abel
  simpa [selfSum, omitted, pairSum, complement] using hgoal

end

set_option maxHeartbeats 2000000 in
/-- The mixed jets of the output children split into the transition band and the earlier bands. -/
private theorem deriv_output_mixed_convolution_split
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j) (α : Space j.val)
    (output : Finset ℝ)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => ((dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩).map fun q =>
            dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word) =
      (∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z) word) +
      ∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
            dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word := by
  classical
  calc
    _ = ∑ e ∈ output,
          (derivTransition_wordConvolution (weight e)
              (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z) word +
            derivTransition_wordConvolution (weight e)
              (fun v => ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
                dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word) := by
        apply Finset.sum_congr rfl
        intro e _
        exact deriv_child_mixed_convolution_split T slot σ L Ls (sign := sign) j hp α e
          (weight e) word z
    _ = _ := Finset.sum_add_distrib

section

local instance {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val} :
    DecidableEq (RawProductIndex A B sign d μ) := Classical.decEq _

set_option maxHeartbeats 2000000 in
/-- After the transition band cancels, the output mixed jets plus the omitted pairs equal
the fiber pair sum, the index complement, and the earlier bands. -/
private theorem deriv_output_mixed_fiber_cancel
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j) (α : Space j.val)
    (tailTerms symTerms output : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hql : j.val < (nextLevel j).val)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => ((dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩).map fun q =>
            dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word) +
      (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then
          derivTransition_wordConvolution (weight (c + s))
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
        else 0) =
      (∑ c : tailTerms, ∑ s ∈ symTerms,
        derivTransition_wordConvolution (weight (c.val + s))
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            (Fin.snoc α c.val) (Fin.snoc (0 : Space j.val) s) v z) word) +
      (∑ e ∈ output,
        ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
            (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
            (Fin.snoc α e))) \
          derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
            hparent htail hsym,
          derivTransition_wordConvolution (weight e)
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              idx.val.1 idx.val.2 v z) word) +
      ∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
            dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word := by
  classical
  let mixed : ℂ :=
    ∑ e ∈ output,
      derivTransition_wordConvolution (weight e)
        (fun v => ((dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩).map fun q =>
          dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word
  let selfSum : ℂ :=
    ∑ e ∈ output,
      derivTransition_wordConvolution (weight e)
        (fun v => dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) j v z) word
  let earlier : ℂ :=
    ∑ e ∈ output,
      derivTransition_wordConvolution (weight e)
        (fun v => ((dBandsAt (p := p) ⟨j.castSucc, α⟩).map fun q =>
          dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word
  let omitted : ℂ :=
    ∑ c ∈ tailTerms, ∑ s ∈ symTerms,
      if c + s ∉ output then
        derivTransition_wordConvolution (weight (c + s))
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
      else 0
  let pairSum : ℂ :=
    ∑ c : tailTerms, ∑ s ∈ symTerms,
      derivTransition_wordConvolution (weight (c.val + s))
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c.val) (Fin.snoc (0 : Space j.val) s) v z) word
  let complement : ℂ :=
    ∑ e ∈ output,
      ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
          (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
          (Fin.snoc α e))) \
        derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
          hparent htail hsym,
        derivTransition_wordConvolution (weight e)
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word
  have hmixed : mixed = selfSum + earlier := by
    simpa [mixed, selfSum, earlier] using
      (deriv_output_mixed_convolution_split T slot σ L Ls (sign := sign) j hp α output
        weight word z)
  have hcancel : selfSum + omitted = pairSum + complement := by
    simpa [selfSum, omitted, pairSum, complement] using
      (deriv_self_band_fiber_cancel T slot σ L Ls (sign := sign) j hp α
        tailTerms symTerms output hparent htail hsym hql weight word z)
  have hgoal : mixed + omitted = pairSum + complement + earlier := by
    rw [hmixed]
    have hswap : (selfSum + earlier) + omitted = (selfSum + omitted) + earlier := by abel
    rw [hswap, hcancel]
  simpa [mixed, omitted, pairSum, complement, earlier] using hgoal

end

/-- A derivative child label is the next level with the exponent appended. -/
private theorem deriv_packetLabel_child_nextLevel
    (j : Fin m) (α : Space j.val) (e : ℝ) :
    PacketLabel.child j α e = ⟨nextLevel j, Fin.snoc α e⟩ :=
  Sigma.ext rfl (heq_of_eq rfl)

set_option maxHeartbeats 2000000 in
/-- The mixed sum over output exponents is the convolution of those child band jets. -/
private theorem deriv_output_mixed_sum_convolution
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (α : Space j.val) (output : Finset ℝ)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ output,
        ((wordSplits word).map fun qp =>
          weight e qp.1 *
            ((dBandsAt (p := p) (PacketLabel.child j α e)).map fun q =>
              dBandJetAt T slot σ L Ls sign
                (PacketLabel.child j α e).1 (PacketLabel.child j α e).2 q qp.2 z).sum).sum) =
      ∑ e ∈ output,
        derivTransition_wordConvolution (weight e)
          (fun v => ((dBandsAt (p := p) ⟨nextLevel j, Fin.snoc α e⟩).map fun q =>
            dBandJetAt T slot σ L Ls sign (nextLevel j) (Fin.snoc α e) q v z).sum) word := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  have hlab : PacketLabel.child j α e = ⟨nextLevel j, Fin.snoc α e⟩ :=
    deriv_packetLabel_child_nextLevel j α e
  rw [hlab]
  simp [derivTransition_wordConvolution]

/-- Rearrangement of the remainder once the transition band has cancelled. -/
private theorem deriv_cancel_rearrange
    (jet tailRem slotTr slotOut leftSum parentBands mixedSub symbolRem pairSum
      mixedConv omitted complement earlier : ℂ)
    (hindex : jet = (tailRem + slotTr - slotOut + leftSum) + parentBands - mixedSub)
    (hfiber : leftSum = symbolRem + pairSum)
    (hmixed : mixedSub = mixedConv)
    (hcancel : mixedConv + omitted = pairSum + complement + earlier) :
    jet =
      tailRem + slotTr - slotOut + symbolRem + omitted - complement - earlier +
        parentBands := by
  have hdiff : pairSum - mixedSub = omitted - complement - earlier := by
    rw [hmixed]
    calc
      pairSum - mixedConv =
          (pairSum + complement + earlier) - (mixedConv + omitted) +
            omitted - complement - earlier := by ring
      _ = omitted - complement - earlier := by rw [hcancel]; ring
  calc
    jet = (tailRem + slotTr - slotOut + leftSum) + parentBands - mixedSub := hindex
    _ = (tailRem + slotTr - slotOut + (symbolRem + pairSum)) + parentBands - mixedSub := by
      rw [hfiber]
    _ = tailRem + slotTr - slotOut + symbolRem + parentBands + (pairSum - mixedSub) := by ring
    _ = tailRem + slotTr - slotOut + symbolRem + parentBands +
          (omitted - complement - earlier) := by rw [hdiff]
    _ = _ := by ring

section

local instance {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val} :
    DecidableEq (RawProductIndex A B sign d μ) := Classical.decEq _

set_option maxHeartbeats 2000000 in
/-- After the self-band cancellation, the output remainder is the tail remainder, the two
truncation gaps, the symbol remainder, the omitted pairs, the index complement, the earlier
bands, and the parent bands. -/
private theorem deriv_output_remainder_after_cancel
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (hparent : (t.prefixValues, (0 : Space t.band.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
        (Nat.le_of_lt t.band.isLt) t.prefixValues)
    (htail : ∀ c ∈ tr.truncation.terms, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (hsym : ∀ s ∈ trs.truncation.terms,
      s ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band 0)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      tr.remainder i (word ++ [slot]) z +
        (∑ c ∈ tr.truncation.terms \ τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) -
        (∑ c ∈ τ.terms \ tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) +
        (∑ a : tr.truncation.terms,
          derivTransition_wordConvolution
            (derivTransition_wordConvolution
              (fun p => complexIndependentJet p (fun y =>
                (a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
                  Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
                ((A.test i).input z))
              (fun v => trs.remainder i v z))
            (fun w => ((L i).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).jet w z) word) +
        (∑ c ∈ tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
          if c + s ∉ τ.terms then
            derivTransition_wordConvolution
              (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
              (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i)
                (fun q h => Ls i q h) hp hql
                (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z) word
          else 0) -
        (∑ e ∈ τ.terms,
          ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π t.band)
              (prefixFamily (symAtlas T.atlas σ t.band) t.band 0) t.sign (nextLevel t.band)
              (Fin.snoc t.prefixValues e))) \
            derivSelfBandIndexSet T slot σ (sign := t.sign) t.band t.prefixValues e
              tr.truncation.terms trs.truncation.terms hparent htail hsym,
            derivTransition_wordConvolution
              (fun r => transitionWeightJet (E i) t.sign t.band e r z)
              (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i)
                (fun q h => Ls i q h) hp hql idx.val.1 idx.val.2 v z) word) -
        (∑ e ∈ τ.terms,
          derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band e r z)
            (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
                (Fin.snoc t.prefixValues e) q v z).sum) word) +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum := by
  classical
  let weight (e : ℝ) : List (ComplexDerivativeSlot (n + k)) → ℂ :=
    fun r => transitionWeightJet (E i) t.sign t.band e r z
  let jet : ℂ :=
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z)
  let tailRem : ℂ := tr.remainder i (word ++ [slot]) z
  let slotTr : ℂ :=
    ∑ c ∈ tr.truncation.terms \ τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign
            (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum
  let slotOut : ℂ :=
    ∑ c ∈ τ.terms \ tr.truncation.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign
            (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum
  let leftSum : ℂ :=
    ∑ a : tr.truncation.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val (qp.1 ++ [slot]) z *
          ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).jet qp.2 z).sum
  let parentBands : ℂ :=
    ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
      dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
        t.prefixValues q word z).sum
  let mixedSub : ℂ :=
    ∑ a : τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
          ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).map fun q =>
            dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
              (PacketLabel.child t.band t.prefixValues a.val).1
              (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum
  let symbolRem : ℂ :=
    ∑ a : tr.truncation.terms,
      derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => trs.remainder i v z))
        (fun w => ((L i).raw t.sign
          (PacketLabel.child t.band t.prefixValues a.val)).jet w z) word
  let pairSum : ℂ :=
    ∑ a : tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
      derivTransition_wordConvolution (weight (a.val + s))
        (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
          hp hql (Fin.snoc t.prefixValues a.val) (Fin.snoc (0 : Space t.band.val) s) v z) word
  let omitted : ℂ :=
    ∑ c ∈ tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
      if c + s ∉ τ.terms then
        derivTransition_wordConvolution (weight (c + s))
          (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
            hp hql (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z) word
      else 0
  let complement : ℂ :=
    ∑ e ∈ τ.terms,
      ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π t.band)
          (prefixFamily (symAtlas T.atlas σ t.band) t.band 0) t.sign (nextLevel t.band)
          (Fin.snoc t.prefixValues e))) \
        derivSelfBandIndexSet T slot σ (sign := t.sign) t.band t.prefixValues e
          tr.truncation.terms trs.truncation.terms hparent htail hsym,
        derivTransition_wordConvolution (weight e)
          (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i) (fun q h => Ls i q h)
            hp hql idx.val.1 idx.val.2 v z) word
  let earlier : ℂ :=
    ∑ e ∈ τ.terms,
      derivTransition_wordConvolution (weight e)
        (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
            (Fin.snoc t.prefixValues e) q v z).sum) word
  let mixedTerm (e : ℝ) : ℂ :=
    ((wordSplits word).map fun qp =>
      weight e qp.1 *
        ((dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues e)).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
            (PacketLabel.child t.band t.prefixValues e).1
            (PacketLabel.child t.band t.prefixValues e).2 q qp.2 z).sum).sum
  let mixedConv : ℂ :=
    ∑ e ∈ τ.terms,
      derivTransition_wordConvolution (weight e)
        (fun v => ((dBandsAt (p := p) ⟨nextLevel t.band, Fin.snoc t.prefixValues e⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
            (Fin.snoc t.prefixValues e) q v z).sum) word
  have hindex :
      jet = (tailRem + slotTr - slotOut + leftSum) + parentBands - mixedSub := by
    simpa [jet, tailRem, slotTr, slotOut, leftSum, parentBands, mixedSub] using
      (deriv_output_remainder_index_split (tailCover := tailCover) (symbolsCover := symbolsCover) (tailReady := tailReady) (bandStart := bandStart) T slot σ R L Ls L' τ ht hp hτ H K tr hz w word hparent.1)
  have hfiber : leftSum = symbolRem + pairSum := by
    simpa [leftSum, symbolRem, pairSum, weight] using
      (deriv_tail_left_slot_symbol_fiber_split (tailCover := tailCover) (symbolsCover := symbolsCover) (ownReady := ownReady) (bandStart := bandStart) T slot σ hR L Ls ht hp H K tr hz
        U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs hql word)
  have hweightSub : mixedSub = ∑ a : τ.terms, mixedTerm a.val := by
    simp [mixedSub, mixedTerm, weight]
  have hcoe : ∑ a : τ.terms, mixedTerm a.val = ∑ e ∈ τ.terms, mixedTerm e := by
    simpa using (Finset.sum_coe_sort (s := τ.terms) (f := mixedTerm))
  have hconv : ∑ e ∈ τ.terms, mixedTerm e = mixedConv := by
    simpa [mixedTerm, mixedConv] using
      (deriv_output_mixed_sum_convolution T slot σ (L i) (fun q h => Ls i q h)
        (sign := t.sign) t.band t.prefixValues τ.terms weight word z)
  have hcancel : mixedConv + omitted = pairSum + complement + earlier := by
    simpa [mixedConv, omitted, pairSum, complement, earlier] using
      (deriv_output_mixed_fiber_cancel T slot σ (L i) (fun q h => Ls i q h)
        (sign := t.sign) t.band hp t.prefixValues tr.truncation.terms trs.truncation.terms
        τ.terms hparent htail hsym hql weight word z)
  have hgoal :=
    deriv_cancel_rearrange jet tailRem slotTr slotOut leftSum parentBands mixedSub
      symbolRem pairSum mixedConv omitted complement earlier hindex hfiber
      (hweightSub.trans (hcoe.trans hconv)) hcancel
  simpa [jet, tailRem, slotTr, slotOut, symbolRem, omitted, complement, earlier,
    parentBands, weight] using hgoal

end

/-- Every retained tail exponent is a child of the tail tree at the output prefix. -/
private theorem deriv_tail_truncation_children
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    {t : TransitionRequest m}
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K) :
    ∀ c ∈ tr.truncation.terms, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues :=
  fun c hc => ((tr.truncation.exact_terms c).mp hc).1

/-- Every retained symbol exponent is a child of the symbol tree at the zero prefix. -/
private theorem deriv_symbol_truncation_children
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (hp : p ≤ t.band)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks) :
    ∀ s ∈ trs.truncation.terms,
      s ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band 0 := by
  intro s hs
  have htree : (symAtlas T.atlas σ t.band).tree = (σ t.band hp).atlas.tree := by
    simp [symAtlas, hp]
  have hmem := ((trs.truncation.exact_terms s).mp hs).1
  exact htree.symm ▸ hmem

/-- A retained tail child plus a retained symbol child that misses the output truncation
has exponent at least the output cutoff. -/
private theorem deriv_output_omitted_pair_gap
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (hp : p ≤ t.band)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hparent : (t.prefixValues, (0 : Space t.band.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
        (Nat.le_of_lt t.band.isLt) t.prefixValues)
    {c s : ℝ} (hc : c ∈ tr.truncation.terms) (hs : s ∈ trs.truncation.terms)
    (hnot : c + s ∉ τ.terms) :
    max 0 t.budget + 1 ≤ c + s := by
  have htail := deriv_tail_truncation_children T slot σ R (t := t) H K tr c hc
  have hsym := deriv_symbol_truncation_children T slot σ R Ls (t := t) hp Hs Ks trs s hs
  have hpair : (Fin.snoc t.prefixValues c, Fin.snoc (0 : Space t.band.val) s) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
        (by omega : t.band.val + 1 ≤ m) (Fin.snoc t.prefixValues (c + s)) :=
    (deriv_rawPrefixProductFiber_snoc_iff_local T.atlas.tree
      (symAtlas T.atlas σ t.band).tree t.sign t.band t.prefixValues (c + s)
      (by omega) t.prefixValues 0 c s).mpr ⟨hparent, htail, hsym, rfl⟩
  have hchildRaw := rawProductChild_of_prefixFiber T.atlas.tree
    (symAtlas T.atlas σ t.band).tree t.sign t.band t.prefixValues (c + s) hpair
  have hband : t.band ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hchild : c + s ∈ (derivAtlas T slot σ).tree.children t.sign t.band t.prefixValues := by
    rw [(derivAtlas_spec T slot σ).1]
    refine Or.inr ?_
    exact Set.mem_iUnion₂.mpr ⟨t.band, hband, hchildRaw⟩
  have hnotSource : c + s ∉ (sourcePrefixTruncation (derivAtlas T slot σ).tree
      t.sign t.band t.prefixValues t.budget).terms := by
    simpa [hτ] using hnot
  exact deriv_source_omitted_child_gap t.sign t.band t.prefixValues t.budget (c + s)
    hchild hnotSource

set_option maxHeartbeats 2000000 in
/-- A self-band pair convolution decays at the output budget once the summed exponent
clears the budget by half and both jets lose only an eighth. -/
private theorem deriv_omitted_pair_convolution_decay
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {i : ι} {E : PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (α : Space j.val) (c s : ℝ)
    (hql : j.val < (nextLevel j).val)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    {M G₁ G₂ Kw : ℝ}
    (hS : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re) (hKw : 0 ≤ Kw)
    (hmargin : M + 2 * (1 / 4 : ℝ) ≤ c + s)
    (hweight : ∀ u ∈ wordSplits word,
      ‖transitionWeightJet (E) sign j (c + s) u.1 z‖ ≤
        Kw * Real.exp (-((c + s) - 1 / 4) *
          (((A.test i).geometry.determination sign j).scale j z).re))
    (hleft : ∀ u, u.Sublist word →
      ‖(L.raw sign ⟨nextLevel j, Fin.snoc α c⟩).jet u z‖ ≤
        Real.exp ((1 / 8) * (((A.test i).geometry.determination sign j).scale j z).re + G₁))
    (hright : ∀ u, u.Sublist word →
      ‖((Ls j hp).raw sign ⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩).jet u z‖ ≤
        Real.exp ((1 / 8) * (((A.test i).geometry.determination sign j).scale j z).re + G₂)) :
    ‖derivTransition_wordConvolution
        (fun r => transitionWeightJet (E) sign j (c + s) r z)
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word‖ ≤
      ((2 : ℝ) ^ word.length * Kw *
        ((2 : ℝ) ^ word.length * ‖(c : ℂ)‖ * Real.exp (G₁ + G₂))) *
        Real.exp (-M * (((A.test i).geometry.determination sign j).scale j z).re) := by
  classical
  let S := (((A.test i).geometry.determination sign j).scale j z).re
  have hRHS : 0 ≤ ((2 : ℝ) ^ word.length * Kw *
      ((2 : ℝ) ^ word.length * ‖(c : ℂ)‖ * Real.exp (G₁ + G₂))) * Real.exp (-M * S) := by
    positivity
  by_cases hboth : UnderPrefix p π ⟨nextLevel j, Fin.snoc α c⟩ ∧
      UnderPrefix j 0 ⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩
  · by_cases hcz : ‖(c : ℂ)‖ = 0
    · have hc0 : (c : ℂ) = 0 := norm_eq_zero.mp hcz
      have hzero : ∀ v, dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z = 0 := by
        intro v
        have hd := deriv_self_band_snoc_convolution T slot σ L Ls (sign := sign) j hp α c s
          hql hboth.1 hboth.2 v z
        rw [hc0] at hd
        simpa [derivTransition_wordConvolution] using hd
      have hconv : derivTransition_wordConvolution
          (fun r => transitionWeightJet E sign j (c + s) r z)
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word = 0 := by
        unfold derivTransition_wordConvolution
        simp [hzero]
      rw [hconv]
      simpa [S, hcz] using hRHS
    · have hpos : 0 < ‖(c : ℂ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcz)
      let Gscale := G₁ + Real.log ‖(c : ℂ)‖
      let leftJet : List (ComplexDerivativeSlot (n + k)) → ℂ :=
        fun u => (c : ℂ) * (L.raw sign ⟨nextLevel j, Fin.snoc α c⟩).jet u z
      let rightJet : List (ComplexDerivativeSlot (n + k)) → ℂ :=
        fun u => ((Ls j hp).raw sign ⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩).jet u z
      have hpair : ∀ v, dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z =
          derivTransition_wordConvolution leftJet rightJet v := by
        intro v
        simpa [leftJet, rightJet] using
          (deriv_self_band_snoc_convolution T slot σ L Ls (sign := sign) j hp α c s
            hql hboth.1 hboth.2 v z)
      have hconvEq : derivTransition_wordConvolution
          (fun r => transitionWeightJet E sign j (c + s) r z)
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word =
          derivTransition_wordConvolution
            (fun r => transitionWeightJet E sign j (c + s) r z)
            (fun v => derivTransition_wordConvolution leftJet rightJet v) word := by
        refine congrArg (fun g => derivTransition_wordConvolution
          (fun r => transitionWeightJet E sign j (c + s) r z) g word) ?_
        ext v
        exact hpair v
      have hleftScaled : ∀ u, u.Sublist word → ‖leftJet u‖ ≤
          Real.exp ((1 / 8) * S + Gscale) := by
        intro u hu
        rw [norm_mul]
        calc
          ‖(c : ℂ)‖ * ‖(L.raw sign ⟨nextLevel j, Fin.snoc α c⟩).jet u z‖ ≤
              ‖(c : ℂ)‖ * Real.exp ((1 / 8) * S + G₁) :=
            mul_le_mul_of_nonneg_left (by simpa [S] using hleft u hu) (norm_nonneg _)
          _ = Real.exp (Real.log ‖(c : ℂ)‖) * Real.exp ((1 / 8) * S + G₁) := by
            rw [Real.exp_log hpos]
          _ = Real.exp ((1 / 8) * S + Gscale) := by
            rw [← Real.exp_add]
            congr 1
            ring
      have hrightJet : ∀ u, u.Sublist word → ‖rightJet u‖ ≤
          Real.exp ((1 / 8) * S + G₂) := by
        intro u hu
        simpa [rightJet, S] using hright u hu
      have hbound := deriv_transition_weighted_pair_jet_norm_le (E) sign j c s
        leftJet rightJet word z (by simpa [S] using hS) hKw hmargin
        (by simpa [S] using hweight) (by simpa [S] using hleftScaled)
        (by simpa [S] using hrightJet)
      have hfactor : Real.exp (Gscale + G₂) = ‖(c : ℂ)‖ * Real.exp (G₁ + G₂) := by
        calc
          Real.exp (Gscale + G₂) = Real.exp (G₁ + Real.log ‖(c : ℂ)‖ + G₂) := rfl
          _ = Real.exp (Real.log ‖(c : ℂ)‖) * Real.exp (G₁ + G₂) := by
            rw [← Real.exp_add]
            congr 1
            ring
          _ = ‖(c : ℂ)‖ * Real.exp (G₁ + G₂) := by rw [Real.exp_log hpos]
      calc
        _ = ‖derivTransition_wordConvolution
            (fun r => transitionWeightJet E sign j (c + s) r z)
            (fun v => derivTransition_wordConvolution leftJet rightJet v) word‖ := by
          rw [hconvEq]
        _ ≤ ((2 : ℝ) ^ word.length * Kw *
            ((2 : ℝ) ^ word.length * Real.exp (Gscale + G₂))) * Real.exp (-M * S) := by
          simpa [S, derivTransition_wordConvolution] using hbound
        _ = ((2 : ℝ) ^ word.length * Kw *
            ((2 : ℝ) ^ word.length * ‖(c : ℂ)‖ * Real.exp (G₁ + G₂))) *
              Real.exp (-M * S) := by
          rw [hfactor]
          ring
  · have hzero : ∀ v, dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
        (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z = 0 := by
      intro v
      unfold dPairLeibnizAt
      rw [if_neg hboth]
    have hconv : derivTransition_wordConvolution
        (fun r => transitionWeightJet E sign j (c + s) r z)
        (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
          (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word = 0 := by
      unfold derivTransition_wordConvolution
      simp [hzero]
    rw [hconv]
    simpa [S] using hRHS

set_option maxHeartbeats 2000000 in
/-- The sum of the omitted self-band pair convolutions decays at the output budget.
Each omitted pair contributes its own weight factor and the norm of its tail exponent. -/
private theorem deriv_omitted_pair_double_sum_decay
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {i : ι} {E : PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (α : Space j.val)
    (hql : j.val < (nextLevel j).val)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (tailTerms symTerms output : Finset ℝ)
    {M G₁ G₂ : ℝ} (Kw : ℝ → ℝ)
    (hS : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re)
    (hKw : ∀ e : ℝ, 0 ≤ Kw e)
    (hmargin : ∀ c ∈ tailTerms, ∀ s ∈ symTerms, c + s ∉ output →
      M + 2 * (1 / 4 : ℝ) ≤ c + s)
    (hweight : ∀ e : ℝ, ∀ u ∈ wordSplits word,
      ‖transitionWeightJet E sign j e u.1 z‖ ≤
        Kw e * Real.exp (-(e - 1 / 4) *
          (((A.test i).geometry.determination sign j).scale j z).re))
    (hleft : ∀ c ∈ tailTerms, ∀ u, u.Sublist word →
      ‖(L.raw sign ⟨nextLevel j, Fin.snoc α c⟩).jet u z‖ ≤
        Real.exp ((1 / 8) * (((A.test i).geometry.determination sign j).scale j z).re + G₁))
    (hright : ∀ s ∈ symTerms, ∀ u, u.Sublist word →
      ‖((Ls j hp).raw sign ⟨nextLevel j, Fin.snoc (0 : Space j.val) s⟩).jet u z‖ ≤
        Real.exp ((1 / 8) * (((A.test i).geometry.determination sign j).scale j z).re + G₂)) :
    ‖∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then
          derivTransition_wordConvolution
            (fun r => transitionWeightJet E sign j (c + s) r z)
            (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
              (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
        else 0‖ ≤
      (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then
          (2 : ℝ) ^ word.length * Kw (c + s) *
            ((2 : ℝ) ^ word.length * ‖(c : ℂ)‖ * Real.exp (G₁ + G₂))
        else 0) *
        Real.exp (-M * (((A.test i).geometry.determination sign j).scale j z).re) := by
  classical
  let S := (((A.test i).geometry.determination sign j).scale j z).re
  let pair (c s : ℝ) : ℂ :=
    derivTransition_wordConvolution
      (fun r => transitionWeightJet E sign j (c + s) r z)
      (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
        (Fin.snoc α c) (Fin.snoc (0 : Space j.val) s) v z) word
  let coef (c s : ℝ) : ℝ :=
    (2 : ℝ) ^ word.length * Kw (c + s) *
      ((2 : ℝ) ^ word.length * ‖(c : ℂ)‖ * Real.exp (G₁ + G₂))
  have hpair : ∀ c ∈ tailTerms, ∀ s ∈ symTerms, c + s ∉ output →
      ‖pair c s‖ ≤ coef c s * Real.exp (-M * S) := by
    intro c hc s hs hnot
    have hdecay := deriv_omitted_pair_convolution_decay T slot σ L Ls j hp α c s hql word z
      (by simpa [S] using hS) (hKw (c + s)) (hmargin c hc s hs hnot)
      (by simpa [S] using hweight (c + s))
      (by simpa [S] using hleft c hc)
      (by simpa [S] using hright s hs)
    simpa [S, pair, coef] using hdecay
  have htermS : ∀ c ∈ tailTerms, ∀ s ∈ symTerms,
      ‖if c + s ∉ output then pair c s else 0‖ ≤
        (if c + s ∉ output then coef c s else 0) * Real.exp (-M * S) := by
    intro c hc s hs
    by_cases hnot : c + s ∉ output
    · rw [if_pos hnot, if_pos hnot]
      exact hpair c hc s hs hnot
    · rw [if_neg hnot, if_neg hnot]
      simp
  have hinner : ∀ c ∈ tailTerms,
      ‖∑ s ∈ symTerms, if c + s ∉ output then pair c s else 0‖ ≤
        (∑ s ∈ symTerms, if c + s ∉ output then coef c s else 0) *
          Real.exp (-M * S) := by
    intro c hc
    calc
      ‖∑ s ∈ symTerms, if c + s ∉ output then pair c s else 0‖ ≤
          ∑ s ∈ symTerms, ‖if c + s ∉ output then pair c s else 0‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ symTerms,
            (if c + s ∉ output then coef c s else 0) * Real.exp (-M * S) :=
          Finset.sum_le_sum (htermS c hc)
      _ = (∑ s ∈ symTerms, if c + s ∉ output then coef c s else 0) *
            Real.exp (-M * S) := by rw [← Finset.sum_mul]
  suffices ‖∑ c ∈ tailTerms, ∑ s ∈ symTerms,
      if c + s ∉ output then pair c s else 0‖ ≤
      (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then coef c s else 0) * Real.exp (-M * S) by
    simpa [S, pair, coef] using this
  calc
    ‖∑ c ∈ tailTerms, ∑ s ∈ symTerms,
        if c + s ∉ output then pair c s else 0‖ ≤
        ∑ c ∈ tailTerms,
          ‖∑ s ∈ symTerms, if c + s ∉ output then pair c s else 0‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ tailTerms,
          (∑ s ∈ symTerms, if c + s ∉ output then coef c s else 0) *
            Real.exp (-M * S) := Finset.sum_le_sum hinner
    _ = (∑ c ∈ tailTerms, ∑ s ∈ symTerms,
          if c + s ∉ output then coef c s else 0) * Real.exp (-M * S) := by
        rw [← Finset.sum_mul]

/-- A child past the lowered budget, added to anything at least the lowest child on the
other side, clears the original budget. -/
private theorem deriv_lowBudget_child_sum_gt (M lo a c : ℝ)
    (ha : lowBudget M lo < a) (hc : lo ≤ c) : max 0 M + 1 < a + c := by
  unfold lowBudget at ha
  by_cases hlo : 0 ≤ lo
  · have hmin : min 0 lo = 0 := min_eq_left hlo
    rw [hmin] at ha
    nlinarith
  · have hlt : lo < 0 := lt_of_not_ge hlo
    have hmin : min 0 lo = lo := min_eq_right (le_of_lt hlt)
    rw [hmin] at ha
    nlinarith

set_option maxHeartbeats 2000000 in
/-- A self-band fiber index outside the retained pairs has vanishing Leibniz jet.
Any live pair of children that sums to an output exponent lies under both cutoffs. -/
private theorem deriv_self_band_complement_pair_zero
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {i : ι} {E : PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (α : Space j.val) (e M : ℝ)
    (he : e < max 0 M + 1)
    (tailTerms symTerms : Finset ℝ)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hgapTail : ∀ c, c ∈ T.atlas.tree.children sign j α → c ∉ tailTerms →
      lowBudget M (childLowerBound (symAtlas T.atlas σ j).tree sign j 0) < c)
    (hgapSym : ∀ s, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0 → s ∉ symTerms →
      lowBudget M (childLowerBound T.atlas.tree sign j α) < s)
    (hql : j.val < (nextLevel j).val)
    (idx : RawProductIndex (weightFamily T.atlas p π j)
      (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j) (Fin.snoc α e))
    (hnot : idx ∉ derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
      hparent htail hsym)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql idx.val.1 idx.val.2 word z = 0 := by
  classical
  by_cases hboth : UnderPrefix p π ⟨nextLevel j, idx.val.1⟩ ∧
      UnderPrefix j 0 ⟨nextLevel j, idx.val.2⟩
  · exfalso
    have hEq : (nextLevel j).val = j.val + 1 := rfl
    let hd0 : (nextLevel j).val ≤ m := Nat.le_of_lt_succ (nextLevel j).isLt
    let hd : j.val + 1 ≤ m := hEq ▸ hd0
    have hfiber0 : idx.val ∈ rawPrefixProductFiber (weightFamily T.atlas p π j).tree
        (prefixFamily (symAtlas T.atlas σ j) j 0).tree sign hd0 (Fin.snoc α e) := by
      have hfin : idx.val ∈
          (finite_rawPrefixProductFiber (weightFamily T.atlas p π j).tree
            (prefixFamily (symAtlas T.atlas σ j) j 0).tree sign hd0 (Fin.snoc α e)).toFinset := by
        simpa [rawProductFiberFinset] using idx.property
      exact (finite_rawPrefixProductFiber (weightFamily T.atlas p π j).tree
        (prefixFamily (symAtlas T.atlas σ j) j 0).tree sign hd0 (Fin.snoc α e)).mem_toFinset.mp hfin
    let v1 : Space (j.val + 1) := hEq ▸ idx.val.1
    let v2 : Space (j.val + 1) := hEq ▸ idx.val.2
    let c := v1 (Fin.last j.val)
    let s := v2 (Fin.last j.val)
    have hpairEq : (v1, v2) = idx.val := by
      simp only [v1, v2]
      exact Prod.eta idx.val
    have hrepr :
        (Fin.snoc (Fin.init v1) c, Fin.snoc (Fin.init v2) s) = (v1, v2) :=
      Prod.ext (Fin.snoc_init_self _) (Fin.snoc_init_self _)
    have hfiberS : (Fin.snoc (Fin.init v1) c, Fin.snoc (Fin.init v2) s) ∈
        rawPrefixProductFiber (weightFamily T.atlas p π j).tree
          (prefixFamily (symAtlas T.atlas σ j) j 0).tree sign hd0 (Fin.snoc α e) := by
      have hfiberV : (v1, v2) ∈ rawPrefixProductFiber (weightFamily T.atlas p π j).tree
          (prefixFamily (symAtlas T.atlas σ j) j 0).tree sign hd0 (Fin.snoc α e) := by
        rw [← hpairEq] at hfiber0
        exact hfiber0
      rw [← hrepr] at hfiberV
      exact hfiberV
    have hfiber' : (Fin.snoc (Fin.init v1) c, Fin.snoc (Fin.init v2) s) ∈
        rawPrefixProductFiber (weightFamily T.atlas p π j).tree
          (prefixFamily (symAtlas T.atlas σ j) j 0).tree sign hd (Fin.snoc α e) :=
      proof_irrel hd0 hd ▸ hfiberS
    have hsplit := (deriv_rawPrefixProductFiber_snoc_iff_local
      (weightFamily T.atlas p π j).tree (prefixFamily (symAtlas T.atlas σ j) j 0).tree
      sign j α e hd (Fin.init v1) (Fin.init v2) c s).mp hfiber'
    rcases hsplit with ⟨hparentPair, hcChild, hsChild, hsum⟩
    have hinit2 : Fin.init v2 = (0 : Space j.val) := by
      ext k
      rcases hboth.2 with ⟨hle, hcoord⟩
      have hk : (⟨k.val, lt_of_lt_of_le k.isLt hle⟩ : Fin (nextLevel j).val) =
          Fin.castSucc k := Fin.ext rfl
      change v2 (Fin.castSucc k) = (0 : Space j.val) k
      have hread : idx.val.2 (Fin.castSucc k) = (0 : Space j.val) k := by
        rw [← hk]
        exact hcoord k
      simpa [v2, hEq] using hread
    have hinit1 : Fin.init v1 = α := by
      have hsumP : Fin.init v1 + Fin.init v2 = α := hparentPair.2.2
      rw [hinit2] at hsumP
      simpa using hsumP
    have hcChild' : c ∈ T.atlas.tree.children sign j α := by
      simpa [weightFamily, hinit1] using hcChild
    have hsChild' : s ∈ (symAtlas T.atlas σ j).tree.children sign j 0 := by
      simpa [prefixFamily, hinit2] using hsChild
    have hcIn : c ∈ tailTerms := by
      by_contra hnotc
      have hlo : childLowerBound (symAtlas T.atlas σ j).tree sign j 0 ≤ s :=
        childLowerBound_le _ _ _ _ hsChild'
      have hbig := deriv_lowBudget_child_sum_gt M _ c s (hgapTail c hcChild' hnotc) hlo
      rw [hsum] at hbig
      exact lt_irrefl _ (lt_trans he hbig)
    have hsIn : s ∈ symTerms := by
      by_contra hnots
      have hlo : childLowerBound T.atlas.tree sign j α ≤ c :=
        childLowerBound_le _ _ _ _ hcChild'
      have hbig := deriv_lowBudget_child_sum_gt M _ s c (hgapSym s hsChild' hnots) hlo
      have hcomm : s + c = e := by rw [add_comm, hsum]
      rw [hcomm] at hbig
      exact lt_irrefl _ (lt_trans he hbig)
    have hval : idx.val = (Fin.snoc α c, Fin.snoc (0 : Space j.val) s) := by
      rw [← hpairEq, ← hrepr, hinit1, hinit2]
    have hmem := (deriv_self_band_index_pair_mem T slot σ (sign := sign) j α e
      tailTerms symTerms hparent htail hsym idx).mpr ⟨c, hcIn, s, hsIn, hsum, hval⟩
    exact hnot hmem
  · unfold dPairLeibnizAt
    rw [if_neg hboth]

section

local instance {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val} :
    DecidableEq (RawProductIndex A B sign d μ) := Classical.decEq _

set_option maxHeartbeats 2000000 in
/-- After the output-only slots vanish, the output remainder is the tail remainder,
the tail-only slots, the symbol remainder, the omitted pairs, the index complement,
the earlier bands, and the parent bands. -/
private theorem deriv_output_remainder_drop_output_gap
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (hparent : (t.prefixValues, (0 : Space t.band.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
        (Nat.le_of_lt t.band.isLt) t.prefixValues)
    (htail : ∀ c ∈ tr.truncation.terms, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (hsym : ∀ s ∈ trs.truncation.terms,
      s ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band 0)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      tr.remainder i (word ++ [slot]) z +
        (∑ c ∈ tr.truncation.terms \ τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) +
        (∑ a : tr.truncation.terms,
          derivTransition_wordConvolution
            (derivTransition_wordConvolution
              (fun p => complexIndependentJet p (fun y =>
                (a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
                  Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
                ((A.test i).input z))
              (fun v => trs.remainder i v z))
            (fun w => ((L i).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).jet w z) word) +
        (∑ c ∈ tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
          if c + s ∉ τ.terms then
            derivTransition_wordConvolution
              (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
              (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i)
                (fun q h => Ls i q h) hp hql
                (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z) word
          else 0) -
        (∑ e ∈ τ.terms,
          ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π t.band)
              (prefixFamily (symAtlas T.atlas σ t.band) t.band 0) t.sign (nextLevel t.band)
              (Fin.snoc t.prefixValues e))) \
            derivSelfBandIndexSet T slot σ (sign := t.sign) t.band t.prefixValues e
              tr.truncation.terms trs.truncation.terms hparent htail hsym,
            derivTransition_wordConvolution
              (fun r => transitionWeightJet (E i) t.sign t.band e r z)
              (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i)
                (fun q h => Ls i q h) hp hql idx.val.1 idx.val.2 v z) word) -
        (∑ e ∈ τ.terms,
          derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band e r z)
            (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
                (Fin.snoc t.prefixValues e) q v z).sum) word) +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum := by
  refine (deriv_output_remainder_after_cancel (tailCover := tailCover) (symbolsCover := symbolsCover) (tailReady := tailReady) (ownReady := ownReady) (bandStart := bandStart) T slot σ R hR L Ls L' τ ht hp hτ H K tr hz w
      U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs hql hparent htail hsym
      word).trans ?_
  rw [deriv_output_only_slot_sum_zero (tailCover := tailCover) T slot σ R L ht τ hτ H K tr hz word]
  simp only [sub_zero]

set_option maxHeartbeats 2000000 in
/-- The self-band indices outside the retained pairs contribute nothing. -/
private theorem deriv_self_band_complement_sum_zero
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {i : ι} {E : PacketEvaluation C (A.test i)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} (j : Fin m) (hp : p ≤ j)
    (α : Space j.val) (M : ℝ)
    (output tailTerms symTerms : Finset ℝ)
    (houtput : ∀ e ∈ output, e < max 0 M + 1)
    (hparent : (α, (0 : Space j.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ j).tree sign
        (Nat.le_of_lt j.isLt) α)
    (htail : ∀ c ∈ tailTerms, c ∈ T.atlas.tree.children sign j α)
    (hsym : ∀ s ∈ symTerms, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0)
    (hgapTail : ∀ c, c ∈ T.atlas.tree.children sign j α → c ∉ tailTerms →
      lowBudget M (childLowerBound (symAtlas T.atlas σ j).tree sign j 0) < c)
    (hgapSym : ∀ s, s ∈ (symAtlas T.atlas σ j).tree.children sign j 0 → s ∉ symTerms →
      lowBudget M (childLowerBound T.atlas.tree sign j α) < s)
    (hql : j.val < (nextLevel j).val)
    (weight : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (∑ e ∈ output,
      ∑ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π j)
          (prefixFamily (symAtlas T.atlas σ j) j 0) sign (nextLevel j)
          (Fin.snoc α e))) \
        derivSelfBandIndexSet T slot σ (sign := sign) j α e tailTerms symTerms
          hparent htail hsym,
        derivTransition_wordConvolution (weight e)
          (fun v => dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
            idx.val.1 idx.val.2 v z) word) = 0 := by
  classical
  refine Finset.sum_eq_zero fun e he => ?_
  refine Finset.sum_eq_zero fun idx hidx => ?_
  have hzero : ∀ v, dPairLeibnizAt T slot σ (sign := sign) L Ls hp hql
      idx.val.1 idx.val.2 v z = 0 := by
    intro v
    exact deriv_self_band_complement_pair_zero T slot σ L Ls j hp α e M (houtput e he)
      tailTerms symTerms hparent htail hsym hgapTail hgapSym hql idx
      (Finset.mem_sdiff.mp hidx).2 v z
  unfold derivTransition_wordConvolution
  simp [hzero]

set_option maxHeartbeats 2000000 in
/-- After the non-retained self-band indices vanish, the output remainder is the tail
remainder, the tail-only slots, the symbol remainder, the omitted pairs, the earlier
bands, and the parent bands. -/
private theorem deriv_output_remainder_drop_complement
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m)
    (ownReady : Hs.Ready (A.test i).path z.re) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (hparent : (t.prefixValues, (0 : Space t.band.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
        (Nat.le_of_lt t.band.isLt) t.prefixValues)
    (htail : ∀ c ∈ tr.truncation.terms, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (hsym : ∀ s ∈ trs.truncation.terms,
      s ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band 0)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      tr.remainder i (word ++ [slot]) z +
        (∑ c ∈ tr.truncation.terms \ τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum) +
        (∑ a : tr.truncation.terms,
          derivTransition_wordConvolution
            (derivTransition_wordConvolution
              (fun p => complexIndependentJet p (fun y =>
                (a.val : ℂ) * Complex.exp (-(a.val : ℂ) *
                  Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
                ((A.test i).input z))
              (fun v => trs.remainder i v z))
            (fun w => ((L i).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).jet w z) word) +
        (∑ c ∈ tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
          if c + s ∉ τ.terms then
            derivTransition_wordConvolution
              (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
              (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i)
                (fun q h => Ls i q h) hp hql
                (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z) word
          else 0) -
        (∑ e ∈ τ.terms,
          derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band e r z)
            (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
                (Fin.snoc t.prefixValues e) q v z).sum) word) +
        ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum := by
  classical
  have hbase := deriv_output_remainder_drop_output_gap (tailCover := tailCover) (symbolsCover := symbolsCover) (tailReady := tailReady) (ownReady := ownReady) (bandStart := bandStart) T slot σ R hR L Ls L' τ ht hp hτ H K tr
    hz w U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs hql hparent htail hsym
    word
  have houtput : ∀ e ∈ τ.terms, e < max 0 t.budget + 1 := by
    intro e he
    have he' : e ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
        t.prefixValues t.budget).terms := by simpa [hτ] using he
    exact ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).exact_terms e).mp he' |>.2
  have hgapTail : ∀ c, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues →
      c ∉ tr.truncation.terms →
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
        t.sign t.band 0) < c := by
    intro c hc hnot
    have hcut : ¬ c < tr.truncation.cutoff := by
      intro hlt
      exact hnot ((tr.truncation.exact_terms c).mpr ⟨hc, hlt⟩)
    exact lt_of_lt_of_le tr.truncation.deeper (le_of_not_gt hcut)
  have hgapSym : ∀ s, s ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band 0 →
      s ∉ trs.truncation.terms →
      lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band t.prefixValues) < s := by
    intro s hs hnot
    have htree : (symAtlas T.atlas σ t.band).tree = (σ t.band hp).atlas.tree := by
      simp [symAtlas, hp]
    have hs' : s ∈ (σ t.band hp).atlas.tree.children t.sign t.band 0 := htree ▸ hs
    have hcut : ¬ s < trs.truncation.cutoff := by
      intro hlt
      exact hnot ((trs.truncation.exact_terms s).mpr ⟨hs', hlt⟩)
    exact lt_of_lt_of_le trs.truncation.deeper (le_of_not_gt hcut)
  have hzero := deriv_self_band_complement_sum_zero T slot σ (L i) (fun q h => Ls i q h)
    t.band hp t.prefixValues t.budget τ.terms tr.truncation.terms trs.truncation.terms
    houtput hparent htail hsym hgapTail hgapSym hql
    (fun e r => transitionWeightJet (E i) t.sign t.band e r z) word z
  rw [hzero, sub_zero] at hbase
  exact hbase

end

set_option maxHeartbeats 2000000 in
/-- A parent band below the output band is the sum of its raw-product Leibniz jets. -/
private theorem deriv_parent_band_jet_fiber
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j : Fin m} (α : Space j.val)
    (q : Fin m) (hq : q ∈ dBandsAt (p := p) ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    dBandJetAt T slot σ L Ls sign j.castSucc α q word z =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily (symAtlas T.atlas σ q) q 0) sign j.castSucc α,
        dPairLeibnizAt T slot σ (sign := sign) L Ls
          (dMem_bandsAt hq).1 (dMem_bandsAt hq).2 idx.val.1 idx.val.2 word z := by
  unfold dBandJetAt
  rw [dif_pos (dMem_bandsAt hq).1, dif_pos (dMem_bandsAt hq).2]

set_option maxHeartbeats 2000000 in
/-- The tail jet at a live fiber prefix expands by that fiber's tail transition. -/
private theorem deriv_tail_fiber_jet_expand
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((L i).raw t.sign ⟨t.band.castSucc, pr.1⟩).jet word z =
      tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum := by
  classical
  have hq : q ∈ bandsFrom p := by simp [bandsFrom, hpq]
  let u : TransitionRequest m :=
    ⟨t.sign, t.band, pr.1,
      lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
        t.sign t.band pr.2)⟩
  refine deriv_transition_parent_expansion_gen (pointCover := tailCover) (bandStart := bandStart) (gateReady := tailReady) (T := A.test i) L tr ?_ ?_ word hz
  · exact deriv_tail_fiber_label_mem T slot σ R ht hq (le_of_lt hqj) pr hpr hpref
  · intro a
    have hchild : a.val ∈ T.atlas.tree.children t.sign t.band pr.1 :=
      ((tr.truncation.exact_terms a.val).mp a.property).1
    have hcut : a.val < max 0 u.budget + 1 := tr.truncation_terms a.val a.property
    have hsource : a.val ∈ (sourcePrefixTruncation T.atlas.tree u.sign u.band
        u.prefixValues u.budget).terms :=
      ((sourcePrefixTruncation T.atlas.tree u.sign u.band u.prefixValues
        u.budget).exact_terms a.val).mpr ⟨hchild, hcut⟩
    simpa [tailRequested] using
      deriv_tail_request_childUse_mem T slot σ R
        (deriv_tail_fiber_transition_mem_of_prefix T slot σ R ht hq hqj pr hpr hpref)
        hsource

set_option maxHeartbeats 2000000 in
/-- The symbol jet at a live fiber prefix expands by that fiber's symbol transition. -/
private theorem deriv_symbol_fiber_jet_expand
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (otherReady : Hs.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((Ls i q hpq).raw t.sign ⟨t.band.castSucc, pr.2⟩).jet word z =
      trs.remainder i word z +
        ∑ a : trs.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((Ls i q hpq).raw t.sign
                (PacketLabel.child t.band pr.2 a.val)).jet qp.2 z).sum := by
  classical
  let u : TransitionRequest m :=
    ⟨t.sign, t.band, pr.2,
      lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
  let tr : TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq) u Hs Ks :=
    { truncation := trs.truncation
      truncation_terms := trs.truncation_terms
      remainder := trs.remainder
      local_remainder := trs.local_remainder
      estimate := trs.estimate }
  have hu : u ∈ derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q t := by
    unfold derivSymbolTransitions
    simp only [if_neg (ne_of_lt hqj), if_pos hqj, List.nil_append]
    apply List.mem_map.mpr
    refine ⟨pr, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩, rfl⟩
    simp [hsym]
  refine deriv_transition_parent_expansion_gen (pointCover := (symbolsCover q hpq)) (bandStart := bandStart) (gateReady := otherReady) (T := A.test i)
    (fun a => Ls a q hpq) tr ?_ ?_ word hz
  · exact deriv_symbol_fiber_label_mem T slot σ R ht hqj pr hpr hsym
  · intro a
    have hchild : a.val ∈ (σ q hpq).atlas.tree.children t.sign t.band pr.2 :=
      ((tr.truncation.exact_terms a.val).mp a.property).1
    have hcut : a.val < max 0 u.budget + 1 := tr.truncation_terms a.val a.property
    have hsource : a.val ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree
        u.sign u.band u.prefixValues u.budget).terms := by
      have htree : (symAtlas T.atlas σ q).tree = (σ q hpq).atlas.tree := by
        simp [symAtlas, hpq]
      have hmem : a.val ∈ (sourcePrefixTruncation (σ q hpq).atlas.tree
          u.sign u.band u.prefixValues u.budget).terms :=
        ((sourcePrefixTruncation (σ q hpq).atlas.tree u.sign u.band
          u.prefixValues u.budget).exact_terms a.val).mpr ⟨hchild, hcut⟩
      exact htree.symm ▸ hmem
    exact deriv_symbol_transition_childUse_mem T slot σ R q ht hu hsource

set_option maxHeartbeats 2000000 in
/-- A live parent-fiber Leibniz jet is the product of the two factor expansions. -/
private theorem deriv_parent_fiber_leibniz_expand
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (otherReady : Hs.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    dPairLeibnizAt T slot σ (sign := t.sign) (d := t.band.castSucc)
        (L i) (fun q h => Ls i q h) hpq hqj pr.1 pr.2 word z =
      ((wordSplits word).map fun uv =>
        (((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            (tr.remainder i uv.1 z +
              ∑ a : tr.truncation.terms,
                ((wordSplits uv.1).map fun qp =>
                  transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                    ((L i).raw t.sign
                      (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum)) *
          (trs.remainder i uv.2 z +
            ∑ c : trs.truncation.terms,
              ((wordSplits uv.2).map fun qp =>
                transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                  ((Ls i q hpq).raw t.sign
                    (PacketLabel.child t.band pr.2 c.val)).jet qp.2 z).sum)).sum := by
  classical
  unfold dPairLeibnizAt
  rw [if_pos ⟨hpref, hsym⟩]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro uv _
  rw [deriv_tail_fiber_jet_expand (tailCover := tailCover) (tailReady := tailReady) (bandStart := bandStart) T slot σ R L t ht hpq hqj pr hpr hpref H K tr uv.1 hz,
    deriv_symbol_fiber_jet_expand (symbolsCover := symbolsCover) (otherReady := otherReady) (bandStart := bandStart) T slot σ R Ls t ht hpq hqj pr hpr hsym Hs Ks trs uv.2 hz]

set_option maxHeartbeats 2000000 in
/-- The error between a live fiber's Leibniz jet and its retained factor product
decays once each factor's remainder and principal part are controlled. -/
private theorem deriv_parent_fiber_split_bound
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (tailReady : H.Ready (A.test i).path z.re)
    (otherReady : Hs.Ready (A.test i).path z.re)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (S M C₁ C₂ Kr₁ Kg Kp₁ Kr₂ : ℝ)
    (hR₁ : ∀ uv ∈ wordSplits word,
      ‖(((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * tr.remainder i uv.1 z)‖ ≤
        Kr₁ * Real.exp (-(M + C₂) * S))
    (hF₂ : ∀ uv ∈ wordSplits word,
      ‖((Ls i q hpq).raw t.sign ⟨t.band.castSucc, pr.2⟩).jet uv.2 z‖ ≤
        Kg * Real.exp (C₂ * S))
    (hP₁ : ∀ uv ∈ wordSplits word,
      ‖(((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          ∑ a : tr.truncation.terms,
            ((wordSplits uv.1).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((L i).raw t.sign
                  (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum)‖ ≤
        Kp₁ * Real.exp (C₁ * S))
    (hR₂ : ∀ uv ∈ wordSplits word,
      ‖trs.remainder i uv.2 z‖ ≤ Kr₂ * Real.exp (-(M + C₁) * S))
    (hKr₁ : 0 ≤ Kr₁) (hKg : 0 ≤ Kg) (hKp₁ : 0 ≤ Kp₁) (hKr₂ : 0 ≤ Kr₂) :
    ‖dPairLeibnizAt T slot σ (sign := t.sign) (d := t.band.castSucc)
        (L i) (fun q h => Ls i q h) hpq hqj pr.1 pr.2 word z -
      ((wordSplits word).map fun uv =>
        ((((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ∑ a : tr.truncation.terms,
              ((wordSplits uv.1).map fun qp =>
                transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                  ((L i).raw t.sign
                    (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum) *
          ∑ c : trs.truncation.terms,
            ((wordSplits uv.2).map fun qp =>
              transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                ((Ls i q hpq).raw t.sign
                  (PacketLabel.child t.band pr.2 c.val)).jet qp.2 z).sum)).sum‖ ≤
      (2 : ℝ) ^ word.length * (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by
  classical
  let coeff : ℂ := ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  let remL (u : List (ComplexDerivativeSlot (n + k))) := tr.remainder i u z
  let remR (u : List (ComplexDerivativeSlot (n + k))) := trs.remainder i u z
  let expandL (u : List (ComplexDerivativeSlot (n + k))) :=
    ∑ a : tr.truncation.terms,
      ((wordSplits u).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum
  let expandR (u : List (ComplexDerivativeSlot (n + k))) :=
    ∑ c : trs.truncation.terms,
      ((wordSplits u).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
          ((Ls i q hpq).raw t.sign
            (PacketLabel.child t.band pr.2 c.val)).jet qp.2 z).sum
  let F₁ (u : List (ComplexDerivativeSlot (n + k))) := coeff * (remL u + expandL u)
  let F₂ (u : List (ComplexDerivativeSlot (n + k))) := remR u + expandR u
  let R₁ (u : List (ComplexDerivativeSlot (n + k))) := coeff * remL u
  let P₁ (u : List (ComplexDerivativeSlot (n + k))) := coeff * expandL u
  let R₂ (u : List (ComplexDerivativeSlot (n + k))) := remR u
  let P₂ (u : List (ComplexDerivativeSlot (n + k))) := expandR u
  have hleibniz := deriv_parent_fiber_leibniz_expand (tailCover := tailCover) (symbolsCover := symbolsCover) (tailReady := tailReady) (otherReady := otherReady) (bandStart := bandStart) T slot σ R L Ls t ht hpq hqj pr hpr
    hpref hsym H K tr Hs Ks trs word hz
  have hF₁eq : ∀ uv ∈ wordSplits word, F₁ uv.1 = R₁ uv.1 + P₁ uv.1 := by
    intro uv _
    dsimp [F₁, R₁, P₁]
    ring
  have hF₂eq : ∀ uv ∈ wordSplits word, F₂ uv.2 = R₂ uv.2 + P₂ uv.2 := by
    intro uv _
    dsimp [F₂, R₂, P₂]
  have hR₁' : ∀ uv ∈ wordSplits word,
      ‖R₁ uv.1‖ ≤ Kr₁ * Real.exp (-(M + C₂) * S) := by
    intro uv huv
    simpa [R₁, remL, coeff] using hR₁ uv huv
  have hF₂' : ∀ uv ∈ wordSplits word,
      ‖F₂ uv.2‖ ≤ Kg * Real.exp (C₂ * S) := by
    intro uv huv
    have hjet := deriv_symbol_fiber_jet_expand (symbolsCover := symbolsCover) (otherReady := otherReady) (bandStart := bandStart) T slot σ R Ls t ht hpq hqj pr hpr hsym
      Hs Ks trs uv.2 hz
    rw [Finset.univ_eq_attach] at hjet
    dsimp [F₂, remR, expandR]
    rw [← hjet]
    exact hF₂ uv huv
  have hP₁' : ∀ uv ∈ wordSplits word,
      ‖P₁ uv.1‖ ≤ Kp₁ * Real.exp (C₁ * S) := by
    intro uv huv
    simpa [P₁, expandL, coeff] using hP₁ uv huv
  have hR₂' : ∀ uv ∈ wordSplits word,
      ‖R₂ uv.2‖ ≤ Kr₂ * Real.exp (-(M + C₁) * S) := by
    intro uv huv
    simpa [R₂, remR] using hR₂ uv huv
  have hsplit := deriv_transition_split_remainder_bound word S M C₁ C₂ Kr₁ Kg Kp₁ Kr₂
    F₁ F₂ R₁ R₂ P₁ P₂ hF₁eq hF₂eq hR₁' hF₂' hP₁' hR₂' hKr₁ hKg hKp₁ hKr₂
  rw [hleibniz]
  simpa [coeff, F₁, F₂, remL, remR, expandL, expandR, P₁, P₂] using hsplit

set_option maxHeartbeats 2000000 in
/-- The retained factor product is the fiber coordinate times the pair jets. -/
private theorem deriv_parent_fiber_principal_pairs
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (_ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k)))
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) :
    ((wordSplits word).map fun uv =>
      ((((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          ∑ a : tr.truncation.terms,
            ((wordSplits uv.1).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((L i).raw t.sign
                  (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum) *
        ∑ c : trs.truncation.terms,
          ((wordSplits uv.2).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
              ((Ls i q hpq).raw t.sign
                (PacketLabel.child t.band pr.2 c.val)).jet qp.2 z).sum)).sum =
      (((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
        ∑ a ∈ tr.truncation.terms.attach,
          ∑ c ∈ trs.truncation.terms.attach,
            ((wordSplits word).map fun uv =>
              transitionWeightJet (E i) t.sign t.band (a.val + c.val) uv.1 z *
                ((wordSplits uv.2).map fun vw =>
                  ((L i).raw t.sign
                    (PacketLabel.child t.band pr.1 a.val)).jet vw.1 z *
                    ((Ls i q hpq).raw t.sign
                      (PacketLabel.child t.band pr.2 c.val)).jet vw.2 z).sum).sum) := by
  classical
  simp only [Finset.univ_eq_attach]
  let coeff : ℂ := ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  have hprod := derivTransition_finite_weighted_expansion_product (E i) t.sign t.band
    tr.truncation.terms trs.truncation.terms
    (fun a u => ((L i).raw t.sign (PacketLabel.child t.band pr.1 a.val)).jet u z)
    (fun c u => ((Ls i q hpq).raw t.sign
      (PacketLabel.child t.band pr.2 c.val)).jet u z)
    word z hz.1
  have hscaled :
      ((wordSplits word).map fun uv =>
        (coeff *
            ∑ a ∈ tr.truncation.terms.attach,
              ((wordSplits uv.1).map fun qp =>
                transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                  ((L i).raw t.sign
                    (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum) *
          ∑ c ∈ trs.truncation.terms.attach,
            ((wordSplits uv.2).map fun qp =>
              transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                ((Ls i q hpq).raw t.sign
                  (PacketLabel.child t.band pr.2 c.val)).jet qp.2 z).sum).sum =
        ((wordSplits word).map fun uv =>
          coeff *
            ((∑ a ∈ tr.truncation.terms.attach,
                ((wordSplits uv.1).map fun qp =>
                  transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                    ((L i).raw t.sign
                      (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum) *
              ∑ c ∈ trs.truncation.terms.attach,
                ((wordSplits uv.2).map fun qp =>
                  transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                    ((Ls i q hpq).raw t.sign
                      (PacketLabel.child t.band pr.2 c.val)).jet qp.2 z).sum)).sum := by
    refine congrArg List.sum (List.map_congr_left ?_)
    intro uv _
    ring
  rw [hscaled]
  have hpull (l : List (List (ComplexDerivativeSlot (n + k)) ×
      List (ComplexDerivativeSlot (n + k)))) (f : _ → ℂ) :
      (l.map fun uv => coeff * f uv).sum = coeff * (l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  rw [hpull]
  exact congrArg (fun w => coeff * w) hprod

/-- A subword of an output derivative is a tail-request derivative, and the live fiber's
tail remainder, scaled by the fiber coordinate, decays at the output budget plus the
symbol-side quarter-loss rate. -/
private theorem deriv_fiber_tail_remainder_scaled
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    (t : TransitionRequest m)
    {q : Fin m} (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) :
    ‖(((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * tr.remainder i v z)‖ ≤
      ‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
        Real.exp (-(t.budget +
            max 0 (1 / 4 - childLowerBound (symAtlas T.atlas σ q).tree
              t.sign t.band pr.2)) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let Lsym := childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let rate := max 0 (1 / 4 - Lsym)
  let coeff : ℂ := ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  have hS : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hvTail : v ∈ (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).derivatives :=
    (tail_derivatives_eq T slot σ R).symm ▸ sub_derivative_tail T slot σ R hword hv
  have hlow : ‖tr.remainder i v z‖ ≤
      K * Real.exp (-lowBudget t.budget Lsym * S) := by
    simpa [Lsym, S] using tr.estimate i v hvTail z
      ⟨(A.test i).mem_ownerRegion_onTail (L i).room t.sign t.band .fringe bandStart hz,
        bandStart.le, hH⟩
  have hmax : 0 ≤ max 0 K := le_max_left _ _
  have hKle : K ≤ max 0 K := le_max_right _ _
  have hexpLow : 0 ≤ Real.exp (-lowBudget t.budget Lsym * S) := Real.exp_nonneg _
  have hstep : K * Real.exp (-lowBudget t.budget Lsym * S) ≤
      max 0 K * Real.exp (-lowBudget t.budget Lsym * S) :=
    mul_le_mul_of_nonneg_right hKle hexpLow
  have hcover : t.budget + rate ≤ lowBudget t.budget Lsym := by
    unfold lowBudget rate
    dsimp [Lsym]
    exact deriv_factor_budget_covers_parent_rate t.budget
      (childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2)
  have hexpLe : Real.exp (-lowBudget t.budget Lsym * S) ≤
      Real.exp (-(t.budget + rate) * S) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hcover hS
    nlinarith
  have hdecay : max 0 K * Real.exp (-lowBudget t.budget Lsym * S) ≤
      max 0 K * Real.exp (-(t.budget + rate) * S) :=
    mul_le_mul_of_nonneg_left hexpLe hmax
  have hrem : ‖tr.remainder i v z‖ ≤
      max 0 K * Real.exp (-(t.budget + rate) * S) :=
    hlow.trans (hstep.trans hdecay)
  rw [norm_mul]
  calc
    ‖coeff‖ * ‖tr.remainder i v z‖ ≤
        ‖coeff‖ * (max 0 K * Real.exp (-(t.budget + rate) * S)) :=
      mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
    _ = ‖coeff‖ * max 0 K * Real.exp (-(t.budget + rate) * S) := by ring

/-- A subword of an output derivative is a symbol-request derivative, and the live fiber's
symbol remainder decays at the output budget plus the tail-side quarter-loss rate. -/
private theorem deriv_fiber_symbol_remainder_rate
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i)}
    (t : TransitionRequest m)
    {q : Fin m} (hpq : p ≤ q)
    (pr : Space t.band.val × Space t.band.val)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : Hs.Ready (A.test i).path z.re) :
    ‖trs.remainder i v z‖ ≤
      max 0 Ks *
        Real.exp (-(t.budget +
            max 0 (1 / 4 - childLowerBound T.atlas.tree t.sign t.band pr.1)) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let Ltail := childLowerBound T.atlas.tree t.sign t.band pr.1
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let rate := max 0 (1 / 4 - Ltail)
  have hS : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hvS : v ∈ (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).derivatives :=
    (symbol_derivatives_eq T slot σ q R).symm ▸
      sub_derivative_symbol T slot σ R (q := q) hword hv
  have hlow : ‖trs.remainder i v z‖ ≤
      Ks * Real.exp (-lowBudget t.budget Ltail * S) := by
    simpa [Ltail, S] using trs.estimate i v hvS z
      ⟨(A.test i).mem_ownerRegion_onTail (Ls i q hpq).room t.sign t.band .fringe bandStart hz,
        bandStart.le, hH⟩
  have hmax : 0 ≤ max 0 Ks := le_max_left _ _
  have hKle : Ks ≤ max 0 Ks := le_max_right _ _
  have hexpLow : 0 ≤ Real.exp (-lowBudget t.budget Ltail * S) := Real.exp_nonneg _
  have hstep : Ks * Real.exp (-lowBudget t.budget Ltail * S) ≤
      max 0 Ks * Real.exp (-lowBudget t.budget Ltail * S) :=
    mul_le_mul_of_nonneg_right hKle hexpLow
  have hcover : t.budget + rate ≤ lowBudget t.budget Ltail := by
    unfold lowBudget rate
    dsimp [Ltail]
    exact deriv_factor_budget_covers_parent_rate t.budget
      (childLowerBound T.atlas.tree t.sign t.band pr.1)
  have hexpLe : Real.exp (-lowBudget t.budget Ltail * S) ≤
      Real.exp (-(t.budget + rate) * S) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hcover hS
    nlinarith
  have hdecay : max 0 Ks * Real.exp (-lowBudget t.budget Ltail * S) ≤
      max 0 Ks * Real.exp (-(t.budget + rate) * S) :=
    mul_le_mul_of_nonneg_left hexpLe hmax
  have hrem : ‖trs.remainder i v z‖ ≤
      max 0 Ks * Real.exp (-(t.budget + rate) * S) :=
    hlow.trans (hstep.trans hdecay)
  simpa [rate, Ltail, S] using hrem

/-- The constant in a weighted child expansion: split count, weight factors, and child growth. -/
private def derivExpansionGrowthConstant (F : FlagSignature m k) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (G Bweight D : ℝ) : ℝ :=
  ∑ a ∈ terms.attach,
    (2 : ℝ) ^ word.length *
      ((wordSplits word).map fun qp =>
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1 a.val
          Bweight D).sum *
      Real.exp G

private theorem derivExpansionGrowthConstant_nonneg (F : FlagSignature m k) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (G Bweight D : ℝ) :
    0 ≤ derivExpansionGrowthConstant F j terms word G Bweight D := by
  unfold derivExpansionGrowthConstant
  apply Finset.sum_nonneg
  intro a _
  refine mul_nonneg (mul_nonneg (by positivity) ?_) (Real.exp_nonneg _)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hx
  exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _

/-- A sum of weighted child jets grows at most at the quarter-loss above the lowest child. -/
private theorem deriv_weighted_expansion_growth
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m) (terms : Finset ℝ)
    (childJet : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (lower G Bweight D : ℝ)
    (hscale : 0 ≤ ((T₀.geometry.determination sign j).scale j z).re)
    (hlower : ∀ a ∈ terms, lower ≤ a)
    (hChild : ∀ a ∈ terms, ∀ u, List.Sublist u word →
      ‖childJet a u‖ ≤
        Real.exp ((1 / 8) * ((T₀.geometry.determination sign j).scale j z).re + G))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet E sign j c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j u c Bweight D *
          Real.exp (-(c - 1 / 8) *
            ((T₀.geometry.determination sign j).scale j z).re)) :
    ‖∑ a : terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E sign j a.val qp.1 z * childJet a.val qp.2).sum‖ ≤
      derivExpansionGrowthConstant F j terms word G Bweight D *
        Real.exp (max 0 (1 / 4 - lower) *
          ((T₀.geometry.determination sign j).scale j z).re) := by
  classical
  let S := ((T₀.geometry.determination sign j).scale j z).re
  let Ksum := derivExpansionGrowthConstant F j terms word G Bweight D
  rw [Finset.univ_eq_attach]
  have hKsum : 0 ≤ Ksum := derivExpansionGrowthConstant_nonneg F j terms word G Bweight D
  have hterm : ∀ a ∈ terms.attach,
      ‖((wordSplits word).map fun qp =>
          transitionWeightJet E sign j a.val qp.1 z * childJet a.val qp.2).sum‖ ≤
        ((2 : ℝ) ^ word.length *
            ((wordSplits word).map fun qp =>
              Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1 a.val
                Bweight D).sum *
            Real.exp G) *
          Real.exp (-(lower - 2 * (1 / 8)) * S) := by
    intro a _
    let facSum := ((wordSplits word).map fun qp =>
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1 a.val
        Bweight D).sum
    have hfacNonneg : 0 ≤ facSum := by
      dsimp [facSum]
      apply List.sum_nonneg
      intro x hx
      obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hx
      exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
    have hweight' : ∀ qp ∈ wordSplits word,
        ‖transitionWeightJet E sign j a.val qp.1 z‖ ≤
          facSum * Real.exp (-(a.val - 1 / 8) * S) := by
      intro qp hqp
      have hfacmem :
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1 a.val
              Bweight D ∈
            (wordSplits word).map fun r =>
              Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j r.1 a.val
                Bweight D :=
        List.mem_map.mpr ⟨qp, hqp, rfl⟩
      have hfac :
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1 a.val
              Bweight D ≤ facSum :=
        List.single_le_sum
          (fun x hx => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
            exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
              _ _ _ _ _ _)
          _ hfacmem
      exact (hWeight a.val qp.1 (wordSplits_sublist word qp hqp).1).trans
        (mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _))
    have hchild' : ∀ qp ∈ wordSplits word,
        ‖childJet a.val qp.2‖ ≤ Real.exp G * Real.exp ((1 / 8) * S) := by
      intro qp hqp
      calc
        _ ≤ Real.exp ((1 / 8) * S + G) :=
          hChild a.val a.property qp.2 (wordSplits_sublist word qp hqp).2
        _ = Real.exp G * Real.exp ((1 / 8) * S) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hweighted := deriv_weighted_child_jet_norm_le (η := 1 / 8)
      (budget := lower - 2 * (1 / 8)) E sign j a.val word z (fun u => childJet a.val u)
      hfacNonneg (Real.exp_nonneg _) hscale
      (by linarith [hlower a.val a.property]) hweight' hchild'
    simpa [facSum, S, mul_assoc, mul_left_comm, mul_comm] using hweighted
  have hsum : ‖∑ a ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E sign j a.val qp.1 z * childJet a.val qp.2).sum‖ ≤
      Ksum * Real.exp (-(lower - 2 * (1 / 8)) * S) := by
    calc
      _ ≤ ∑ a ∈ terms.attach,
          ‖((wordSplits word).map fun qp =>
            transitionWeightJet E sign j a.val qp.1 z * childJet a.val qp.2).sum‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a ∈ terms.attach,
          ((2 : ℝ) ^ word.length *
              ((wordSplits word).map fun qp =>
                Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j qp.1
                  a.val Bweight D).sum *
              Real.exp G) *
            Real.exp (-(lower - 2 * (1 / 8)) * S) :=
        Finset.sum_le_sum hterm
      _ = Ksum * Real.exp (-(lower - 2 * (1 / 8)) * S) := by
        simp only [Ksum, derivExpansionGrowthConstant]
        rw [← Finset.sum_mul]
  have hshift : -(lower - 2 * (1 / 8)) ≤ max 0 (1 / 4 - lower) := by
    have hright : 1 / 4 - lower ≤ max 0 (1 / 4 - lower) := le_max_right _ _
    linarith
  have hexp : Real.exp (-(lower - 2 * (1 / 8)) * S) ≤
      Real.exp (max 0 (1 / 4 - lower) * S) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hshift hscale
  have hbound : ‖∑ a ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E sign j a.val qp.1 z * childJet a.val qp.2).sum‖ ≤
      Ksum * Real.exp (max 0 (1 / 4 - lower) * S) :=
    hsum.trans (mul_le_mul_of_nonneg_left hexp hKsum)
  simpa [Ksum, S] using hbound

/-- The same expansion bound on every left subword, with one constant for the whole word. -/
private def derivExpansionSplitsConstant (F : FlagSignature m k) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (G Bweight D : ℝ) : ℝ :=
  ((wordSplits word).map fun uv =>
    derivExpansionGrowthConstant F j terms uv.1 G Bweight D).sum

private theorem derivExpansionSplitsConstant_nonneg (F : FlagSignature m k) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (G Bweight D : ℝ) :
    0 ≤ derivExpansionSplitsConstant F j terms word G Bweight D := by
  unfold derivExpansionSplitsConstant
  apply List.sum_nonneg
  intro x hx
  obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hx
  exact derivExpansionGrowthConstant_nonneg F j terms uv.1 G Bweight D

private theorem deriv_weighted_expansion_splits_growth
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m) (terms : Finset ℝ)
    (childJet : ℝ → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (lower G Bweight D : ℝ)
    (hscale : 0 ≤ ((T₀.geometry.determination sign j).scale j z).re)
    (hlower : ∀ a ∈ terms, lower ≤ a)
    (hChild : ∀ a ∈ terms, ∀ u, List.Sublist u word →
      ‖childJet a u‖ ≤
        Real.exp ((1 / 8) * ((T₀.geometry.determination sign j).scale j z).re + G))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet E sign j c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j u c Bweight D *
          Real.exp (-(c - 1 / 8) *
            ((T₀.geometry.determination sign j).scale j z).re)) :
    ∀ uv ∈ wordSplits word,
      ‖∑ a : terms,
          ((wordSplits uv.1).map fun qp =>
            transitionWeightJet E sign j a.val qp.1 z * childJet a.val qp.2).sum‖ ≤
        derivExpansionSplitsConstant F j terms word G Bweight D *
          Real.exp (max 0 (1 / 4 - lower) *
            ((T₀.geometry.determination sign j).scale j z).re) := by
  intro uv huv
  have hsub : List.Sublist uv.1 word := (wordSplits_sublist word uv huv).1
  have hone := deriv_weighted_expansion_growth (E := E) sign j terms childJet uv.1 z lower G
    Bweight D hscale hlower
    (fun a ha u hu => hChild a ha u (hu.trans hsub))
    (fun c u hu => hWeight c u (hu.trans hsub))
  have hmem : derivExpansionGrowthConstant F j terms uv.1 G Bweight D ∈
      (wordSplits word).map fun st =>
        derivExpansionGrowthConstant F j terms st.1 G Bweight D :=
    List.mem_map.mpr ⟨uv, huv, rfl⟩
  have hle : derivExpansionGrowthConstant F j terms uv.1 G Bweight D ≤
      derivExpansionSplitsConstant F j terms word G Bweight D := by
    unfold derivExpansionSplitsConstant
    exact List.single_le_sum
      (fun x hx => by
        obtain ⟨st, _, rfl⟩ := List.mem_map.mp hx
        exact derivExpansionGrowthConstant_nonneg F j terms st.1 G Bweight D)
      _ hmem
  exact hone.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))

/-- The live fiber's tail expansion, scaled by the fiber coordinate, grows at most at the
tail-side quarter-loss rate. -/
private theorem deriv_fiber_tail_expansion_splits
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    (t : TransitionRequest m)
    {q : Fin m} (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k)))
    (i : ι) (z : ℂ) (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (G Bweight D : ℝ)
    (hChild : ∀ a ∈ tr.truncation.terms, ∀ u, List.Sublist u word →
      ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + G))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ∀ uv ∈ wordSplits word,
      ‖(((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          ∑ a : tr.truncation.terms,
            ((wordSplits uv.1).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((L i).raw t.sign (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum)‖ ≤
        ‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
          derivExpansionSplitsConstant F t.band tr.truncation.terms word G Bweight D *
          Real.exp (max 0 (1 / 4 - childLowerBound T.atlas.tree t.sign t.band pr.1) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let Ltail := childLowerBound T.atlas.tree t.sign t.band pr.1
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let rate := max 0 (1 / 4 - Ltail)
  let coeff : ℂ := ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  let Ksum := derivExpansionSplitsConstant F t.band tr.truncation.terms word G Bweight D
  have hscale : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hlower : ∀ a ∈ tr.truncation.terms, Ltail ≤ a := by
    intro a ha
    exact childLowerBound_le T.atlas.tree t.sign t.band pr.1
      ((tr.truncation.exact_terms a).mp ha).1
  have hsplits := deriv_weighted_expansion_splits_growth (E := E i) t.sign t.band
    tr.truncation.terms
    (fun a u => ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z)
    word z Ltail G Bweight D hscale hlower hChild hWeight
  intro uv huv
  have hgrow := hsplits uv huv
  have hfinal : ‖coeff *
        ∑ a : tr.truncation.terms,
          ((wordSplits uv.1).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum‖ ≤
      ‖coeff‖ * Ksum * Real.exp (rate * S) := by
    rw [norm_mul]
    calc
      ‖coeff‖ * ‖∑ a : tr.truncation.terms,
          ((wordSplits uv.1).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum‖ ≤
          ‖coeff‖ * (Ksum * Real.exp (rate * S)) :=
        mul_le_mul_of_nonneg_left hgrow (norm_nonneg _)
      _ = ‖coeff‖ * Ksum * Real.exp (rate * S) := by ring
  simpa [coeff, Ksum, rate, Ltail, S] using hfinal

/-- The expansion constant summed over the right subwords of a word. -/
private def derivExpansionRightConstant (F : FlagSignature m k) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (G Bweight D : ℝ) : ℝ :=
  ((wordSplits word).map fun uv =>
    derivExpansionGrowthConstant F j terms uv.2 G Bweight D).sum

private theorem derivExpansionRightConstant_nonneg (F : FlagSignature m k) (j : Fin m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (G Bweight D : ℝ) :
    0 ≤ derivExpansionRightConstant F j terms word G Bweight D := by
  unfold derivExpansionRightConstant
  apply List.sum_nonneg
  intro x hx
  obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hx
  exact derivExpansionGrowthConstant_nonneg F j terms uv.2 G Bweight D

/-- The symbol jet on each right subword grows at most at the symbol-side quarter-loss rate.
The remainder is absorbed as a constant, and the expansion pays the child growth. -/
private theorem deriv_fiber_symbol_jet_splits
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : Hs.Ready (A.test i).path z.re)
    (G Bweight D : ℝ)
    (hChild : ∀ a ∈ trs.truncation.terms, ∀ u, List.Sublist u word →
      ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + G))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ∀ uv ∈ wordSplits word,
      ‖((Ls i q hpq).raw t.sign ⟨t.band.castSucc, pr.2⟩).jet uv.2 z‖ ≤
        (max 0 Ks +
            derivExpansionRightConstant F t.band trs.truncation.terms word G Bweight D) *
          Real.exp (max 0 (1 / 4 -
              childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let Lbudget := childLowerBound T.atlas.tree t.sign t.band pr.1
  let Lsym := childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let rate := max 0 (1 / 4 - Lsym)
  let Ksum := derivExpansionRightConstant F t.band trs.truncation.terms word G Bweight D
  have hscale : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hrate0 : 0 ≤ rate := le_max_left _ _
  have hexpOne : 1 ≤ Real.exp (rate * S) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hrate0 hscale)
  have hlower : ∀ a ∈ trs.truncation.terms, Lsym ≤ a := by
    intro a ha
    have hchild : a ∈ (σ q hpq).atlas.tree.children t.sign t.band pr.2 :=
      ((trs.truncation.exact_terms a).mp ha).1
    have htree : (symAtlas T.atlas σ q).tree = (σ q hpq).atlas.tree := by
      simp [symAtlas, hpq]
    exact childLowerBound_le (symAtlas T.atlas σ q).tree t.sign t.band pr.2
      (htree.symm ▸ hchild)
  intro uv huv
  have hsub : List.Sublist uv.2 word := (wordSplits_sublist word uv huv).2
  have hvS : uv.2 ∈ (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).derivatives :=
    (symbol_derivatives_eq T slot σ q R).symm ▸
      sub_derivative_symbol T slot σ R (q := q) hword hsub
  have hlow : ‖trs.remainder i uv.2 z‖ ≤
      Ks * Real.exp (-lowBudget t.budget Lbudget * S) := by
    simpa [Lbudget, S] using trs.estimate i uv.2 hvS z
      ⟨(A.test i).mem_ownerRegion_onTail (Ls i q hpq).room t.sign t.band .fringe bandStart hz,
        bandStart.le, hH⟩
  have hremConst : ‖trs.remainder i uv.2 z‖ ≤ max 0 Ks := by
    have hKle : Ks ≤ max 0 Ks := le_max_right _ _
    have hbudget : 0 ≤ lowBudget t.budget Lbudget := by
      unfold lowBudget
      have hM : 0 ≤ max 0 t.budget := le_max_left _ _
      have hmin : min 0 Lbudget ≤ 0 := min_le_left _ _
      linarith
    have hexpLe : Real.exp (-lowBudget t.budget Lbudget * S) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg hbudget hscale]
    calc
      _ ≤ Ks * Real.exp (-lowBudget t.budget Lbudget * S) := hlow
      _ ≤ max 0 Ks * Real.exp (-lowBudget t.budget Lbudget * S) :=
        mul_le_mul_of_nonneg_right hKle (Real.exp_nonneg _)
      _ ≤ max 0 Ks * 1 := mul_le_mul_of_nonneg_left hexpLe (le_max_left _ _)
      _ = max 0 Ks := by ring
  have hone := deriv_weighted_expansion_growth (E := E i) t.sign t.band
    trs.truncation.terms
    (fun a u => ((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z)
    uv.2 z Lsym G Bweight D hscale hlower
    (fun a ha u hu => hChild a ha u (hu.trans hsub))
    (fun c u hu => hWeight c u (hu.trans hsub))
  have hgrow : ‖∑ a : trs.truncation.terms,
        ((wordSplits uv.2).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a.val)).jet qp.2 z).sum‖ ≤
      derivExpansionGrowthConstant F t.band trs.truncation.terms uv.2 G Bweight D *
        Real.exp (rate * S) := by
    simpa [rate, Lsym, S] using hone
  have hmem : derivExpansionGrowthConstant F t.band trs.truncation.terms uv.2 G Bweight D ∈
      (wordSplits word).map fun st =>
        derivExpansionGrowthConstant F t.band trs.truncation.terms st.2 G Bweight D :=
    List.mem_map.mpr ⟨uv, huv, rfl⟩
  have hle : derivExpansionGrowthConstant F t.band trs.truncation.terms uv.2 G Bweight D ≤
      Ksum := by
    unfold Ksum derivExpansionRightConstant
    exact List.single_le_sum
      (fun x hx => by
        obtain ⟨st, _, rfl⟩ := List.mem_map.mp hx
        exact derivExpansionGrowthConstant_nonneg F t.band trs.truncation.terms st.2
          G Bweight D)
      _ hmem
  have hjet := deriv_symbol_fiber_jet_expand (symbolsCover := symbolsCover) (otherReady := hH) (bandStart := bandStart) T slot σ R Ls t ht hpq hqj pr hpr hsym
    Hs Ks trs uv.2 hz
  have hfinal : ‖((Ls i q hpq).raw t.sign ⟨t.band.castSucc, pr.2⟩).jet uv.2 z‖ ≤
      (max 0 Ks + Ksum) * Real.exp (rate * S) := by
    rw [hjet]
    calc
      _ ≤ ‖trs.remainder i uv.2 z‖ +
          ‖∑ a : trs.truncation.terms,
            ((wordSplits uv.2).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((Ls i q hpq).raw t.sign
                  (PacketLabel.child t.band pr.2 a.val)).jet qp.2 z).sum‖ :=
        norm_add_le _ _
      _ ≤ max 0 Ks +
          derivExpansionGrowthConstant F t.band trs.truncation.terms uv.2 G Bweight D *
            Real.exp (rate * S) := add_le_add hremConst hgrow
      _ ≤ max 0 Ks * Real.exp (rate * S) +
          derivExpansionGrowthConstant F t.band trs.truncation.terms uv.2 G Bweight D *
            Real.exp (rate * S) := by
        apply add_le_add _ (le_refl _)
        calc
          max 0 Ks = max 0 Ks * 1 := by ring
          _ ≤ max 0 Ks * Real.exp (rate * S) :=
            mul_le_mul_of_nonneg_left hexpOne (le_max_left _ _)
      _ = (max 0 Ks +
          derivExpansionGrowthConstant F t.band trs.truncation.terms uv.2 G Bweight D) *
            Real.exp (rate * S) := by ring
      _ ≤ (max 0 Ks + Ksum) * Real.exp (rate * S) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact add_le_add_right hle (max 0 Ks)
  simpa [rate, Lsym, S, Ksum] using hfinal

set_option maxHeartbeats 2000000 in
/-- On a live fiber, the Leibniz jet differs from the fiber coordinate times the retained
pair jets by a term that decays at the output budget. -/
private theorem deriv_fiber_leibniz_pair_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
    (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) (hHs : Hs.Ready (A.test i).path z.re)
    (Gtail Gsym Bweight D : ℝ)
    (hChildTail : ∀ a ∈ tr.truncation.terms, ∀ u, List.Sublist u word →
      ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ a ∈ trs.truncation.terms, ∀ u, List.Sublist u word →
      ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖dPairLeibnizAt T slot σ (sign := t.sign) (d := t.band.castSucc)
        (L i) (fun q h => Ls i q h) hpq hqj pr.1 pr.2 word z -
      (((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
        ∑ a ∈ tr.truncation.terms.attach,
          ∑ c ∈ trs.truncation.terms.attach,
            ((wordSplits word).map fun uv =>
              transitionWeightJet (E i) t.sign t.band (a.val + c.val) uv.1 z *
                ((wordSplits uv.2).map fun vw =>
                  ((L i).raw t.sign
                    (PacketLabel.child t.band pr.1 a.val)).jet vw.1 z *
                    ((Ls i q hpq).raw t.sign
                      (PacketLabel.child t.band pr.2 c.val)).jet vw.2 z).sum).sum)‖ ≤
      (2 : ℝ) ^ word.length *
        (‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
            (max 0 Ks +
              derivExpansionRightConstant F t.band trs.truncation.terms word Gsym
                Bweight D) +
          ‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
            derivExpansionSplitsConstant F t.band tr.truncation.terms word Gtail
              Bweight D *
            max 0 Ks) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let Ltail := childLowerBound T.atlas.tree t.sign t.band pr.1
  let Lsym := childLowerBound (symAtlas T.atlas σ q).tree t.sign t.band pr.2
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let M := t.budget
  let C₁ := max 0 (1 / 4 - Ltail)
  let C₂ := max 0 (1 / 4 - Lsym)
  let coeff : ℂ := ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  let Kr₁ := ‖coeff‖ * max 0 K
  let Kg := max 0 Ks +
    derivExpansionRightConstant F t.band trs.truncation.terms word Gsym Bweight D
  let Kp₁ := ‖coeff‖ *
    derivExpansionSplitsConstant F t.band tr.truncation.terms word Gtail Bweight D
  let Kr₂ := max 0 Ks
  have hR₁ : ∀ uv ∈ wordSplits word,
      ‖coeff * tr.remainder i uv.1 z‖ ≤ Kr₁ * Real.exp (-(M + C₂) * S) := by
    intro uv huv
    have hsub : List.Sublist uv.1 word := (wordSplits_sublist word uv huv).1
    have htail := deriv_fiber_tail_remainder_scaled (bandStart := bandStart) T slot σ R t hqj pr H K tr
      word hword uv.1 hsub i z hz hH
    simpa only [Kr₁, coeff, M, C₂, S, Lsym] using htail
  have hF₂ : ∀ uv ∈ wordSplits word,
      ‖((Ls i q hpq).raw t.sign ⟨t.band.castSucc, pr.2⟩).jet uv.2 z‖ ≤
        Kg * Real.exp (C₂ * S) := by
    intro uv huv
    have hjet := deriv_fiber_symbol_jet_splits (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R Ls t ht hpq hqj pr hpr hsym
      Hs Ks trs word hword i z hz hHs Gsym Bweight D hChildSym hWeight uv huv
    simpa only [Kg, C₂, S, Lsym] using hjet
  have hP₁ : ∀ uv ∈ wordSplits word,
      ‖coeff *
          ∑ a : tr.truncation.terms,
            ((wordSplits uv.1).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((L i).raw t.sign
                  (PacketLabel.child t.band pr.1 a.val)).jet qp.2 z).sum‖ ≤
        Kp₁ * Real.exp (C₁ * S) := by
    intro uv huv
    have hgrow := deriv_fiber_tail_expansion_splits T slot σ R t hqj pr H K tr word
      i z hz Gtail Bweight D hChildTail hWeight uv huv
    simpa only [Kp₁, coeff, C₁, S, Ltail] using hgrow
  have hR₂ : ∀ uv ∈ wordSplits word,
      ‖trs.remainder i uv.2 z‖ ≤ Kr₂ * Real.exp (-(M + C₁) * S) := by
    intro uv huv
    have hsub : List.Sublist uv.2 word := (wordSplits_sublist word uv huv).2
    have hsymRem := deriv_fiber_symbol_remainder_rate (bandStart := bandStart) T slot σ R t hpq pr Hs Ks trs
      word hword uv.2 hsub i z hz hHs
    simpa only [Kr₂, M, C₁, S, Ltail] using hsymRem
  have hKr₁ : 0 ≤ Kr₁ := mul_nonneg (norm_nonneg _) (le_max_left _ _)
  have hKg : 0 ≤ Kg := add_nonneg (le_max_left _ _)
    (derivExpansionRightConstant_nonneg F t.band trs.truncation.terms word Gsym Bweight D)
  have hKp₁ : 0 ≤ Kp₁ := mul_nonneg (norm_nonneg _)
    (derivExpansionSplitsConstant_nonneg F t.band tr.truncation.terms word Gtail Bweight D)
  have hKr₂ : 0 ≤ Kr₂ := le_max_left _ _
  have hsplit := deriv_parent_fiber_split_bound (tailCover := tailCover) (symbolsCover := symbolsCover) (tailReady := hH) (otherReady := hHs) (bandStart := bandStart) T slot σ R L Ls t ht hpq hqj pr hpr
    hpref hsym H K tr Hs Ks trs word hz S M C₁ C₂ Kr₁ Kg Kp₁ Kr₂
    hR₁ hF₂ hP₁ hR₂ hKr₁ hKg hKp₁ hKr₂
  have hpairs := deriv_parent_fiber_principal_pairs T slot σ R L Ls t ht hpq hqj pr
    H K tr Hs Ks trs word (i := i) (z := z) hz
  rw [hpairs] at hsplit
  simpa only [S, M, Kr₁, Kg, Kp₁, Kr₂, coeff, C₁, C₂, Ltail, Lsym] using hsplit

/-- A retained tail child and a retained symbol child of one mixed fiber, whose exponents
miss the output truncation, sum to at least the output cutoff. -/
private theorem deriv_fiber_omitted_pair_gap
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    {q : Fin m} (hpq : p ≤ q)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {a c : ℝ} (ha : a ∈ tr.truncation.terms) (hc : c ∈ trs.truncation.terms)
    (hnot : a + c ∉ τ.terms) :
    max 0 t.budget + 1 ≤ a + c := by
  classical
  have htailChild : a ∈ T.atlas.tree.children t.sign t.band pr.1 :=
    ((tr.truncation.exact_terms a).mp ha).1
  have hsymChild : c ∈ (symAtlas T.atlas σ q).tree.children t.sign t.band pr.2 := by
    have hchild : c ∈ (σ q hpq).atlas.tree.children t.sign t.band pr.2 :=
      ((trs.truncation.exact_terms c).mp hc).1
    have htree : (symAtlas T.atlas σ q).tree = (σ q hpq).atlas.tree := by
      simp [symAtlas, hpq]
    exact htree.symm ▸ hchild
  let hdCast : (t.band.castSucc).val ≤ m := Nat.le_of_lt_succ (t.band.castSucc).isLt
  have hsetW : pr ∈ rawPrefixProductFiber (weightFamily T.atlas p π q).tree
      (prefixFamily (symAtlas T.atlas σ q) q 0).tree t.sign hdCast t.prefixValues := by
    have hfin : pr ∈ (finite_rawPrefixProductFiber (weightFamily T.atlas p π q).tree
        (prefixFamily (symAtlas T.atlas σ q) q 0).tree t.sign hdCast
        t.prefixValues).toFinset := by
      simpa [mixedFiber, rawProductFiberFinset] using hpr
    exact (finite_rawPrefixProductFiber (weightFamily T.atlas p π q).tree
      (prefixFamily (symAtlas T.atlas σ q) q 0).tree t.sign hdCast
      t.prefixValues).mem_toFinset.mp hfin
  have hset : pr ∈ rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ q).tree
      t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues := by
    simpa [weightFamily, prefixFamily] using
      proof_irrel hdCast (Nat.le_of_lt t.band.isLt) ▸ hsetW
  let hdSucc : t.band.val + 1 ≤ m := Nat.succ_le_of_lt t.band.isLt
  have hpair : (Fin.snoc pr.1 a, Fin.snoc pr.2 c) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ q).tree t.sign hdSucc
        (Fin.snoc t.prefixValues (a + c)) :=
    (deriv_rawPrefixProductFiber_snoc_iff_local T.atlas.tree
      (symAtlas T.atlas σ q).tree t.sign t.band t.prefixValues (a + c) hdSucc
      pr.1 pr.2 a c).mpr ⟨hset, htailChild, hsymChild, rfl⟩
  have hchildRaw : a + c ∈ rawProductChildren T.atlas.tree (symAtlas T.atlas σ q).tree
      t.sign t.band t.prefixValues :=
    rawProductChild_of_prefixFiber T.atlas.tree (symAtlas T.atlas σ q).tree
      t.sign t.band t.prefixValues (a + c) (proof_irrel hdSucc _ ▸ hpair)
  have hband : q ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
  have hchild : a + c ∈ (derivAtlas T slot σ).tree.children t.sign t.band t.prefixValues := by
    rw [(derivAtlas_spec T slot σ).1]
    refine Or.inr ?_
    exact Set.mem_iUnion₂.mpr ⟨q, hband, hchildRaw⟩
  have hnotSource : a + c ∉ (sourcePrefixTruncation (derivAtlas T slot σ).tree
      t.sign t.band t.prefixValues t.budget).terms := by
    simpa [hτ] using hnot
  exact deriv_source_omitted_child_gap t.sign t.band t.prefixValues t.budget (a + c)
    hchild hnotSource

/-- One mixed-fiber pair that misses the output truncation decays at the output budget. -/
private theorem deriv_fiber_omitted_pair_jet_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    {q : Fin m} (hpq : p ≤ q)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {a c : ℝ} (ha : a ∈ tr.truncation.terms) (hc : c ∈ trs.truncation.terms)
    (hnot : a + c ∉ τ.terms)
    (word : List (ComplexDerivativeSlot (n + k)))
    (i : ι) (z : ℂ) (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (Gtail Gsym Kw : ℝ) (hKw : 0 ≤ Kw)
    (hleft : ∀ u, List.Sublist u word →
      ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hright : ∀ u, List.Sublist u word →
      ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 c)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hweight : ∀ u ∈ wordSplits word,
      ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
        Kw * Real.exp (-((a + c) - 1 / 4) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖((wordSplits word).map fun uv =>
        transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
          ((wordSplits uv.2).map fun vw =>
            ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet vw.1 z *
              ((Ls i q hpq).raw t.sign
                (PacketLabel.child t.band pr.2 c)).jet vw.2 z).sum).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw *
          ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym))) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hgap := deriv_fiber_omitted_pair_gap T slot σ R Ls t hpq pr hpr H K tr Hs Ks trs
    τ hτ ha hc hnot
  have hS : 0 ≤ (((A.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hmargin : t.budget + 2 * (1 / 4 : ℝ) ≤ a + c := by
    have hcut : t.budget ≤ max 0 t.budget := le_max_right _ _
    nlinarith
  exact deriv_transition_weighted_pair_jet_norm_le (M := t.budget) (E i) t.sign t.band a c
    (fun u => ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z)
    (fun u => ((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 c)).jet u z)
    word z hS hKw hmargin hweight hleft hright

/-- The omitted pairs of one mixed fiber decay together at the output budget. -/
private theorem deriv_fiber_omitted_pair_sum_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    {q : Fin m} (hpq : p ≤ q)
    (pr : Space t.band.val × Space t.band.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
      t.band.castSucc t.prefixValues)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, pr.1,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
          t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q hpq).atlas A E (fun a => Ls a q hpq)
      ⟨t.sign, t.band, pr.2,
        lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k)))
    (i : ι) (z : ℂ) (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (Gtail Gsym : ℝ) (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hleft : ∀ a ∈ tr.truncation.terms, ∀ u, List.Sublist u word →
      ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hright : ∀ c ∈ trs.truncation.terms, ∀ u, List.Sublist u word →
      ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 c)).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hweight : ∀ a ∈ tr.truncation.terms, ∀ c ∈ trs.truncation.terms, ∀ u ∈ wordSplits word,
      ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
        Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖∑ a ∈ tr.truncation.terms, ∑ c ∈ trs.truncation.terms,
        if a + c ∈ τ.terms then 0 else
          ((wordSplits word).map fun uv =>
            transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
              ((wordSplits uv.2).map fun vw =>
                ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet vw.1 z *
                  ((Ls i q hpq).raw t.sign
                    (PacketLabel.child t.band pr.2 c)).jet vw.2 z).sum).sum‖ ≤
      (∑ a ∈ tr.truncation.terms, ∑ c ∈ trs.truncation.terms,
        if a + c ∈ τ.terms then 0 else
          (2 : ℝ) ^ word.length * Kw (a + c) *
            ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym))) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-t.budget * S)
  let pairJet (a c : ℝ) : ℂ :=
    ((wordSplits word).map fun uv =>
      transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
        ((wordSplits uv.2).map fun vw =>
          ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet vw.1 z *
            ((Ls i q hpq).raw t.sign
              (PacketLabel.child t.band pr.2 c)).jet vw.2 z).sum).sum
  let pairConstant (e : ℝ) : ℝ :=
    (2 : ℝ) ^ word.length * Kw e *
      ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym))
  have hdropped (a c : ℝ) (ha : a ∈ tr.truncation.terms) (hc : c ∈ trs.truncation.terms) :
      ‖if a + c ∈ τ.terms then 0 else pairJet a c‖ ≤
        if a + c ∈ τ.terms then 0 else pairConstant (a + c) * decay := by
    by_cases hkeep : a + c ∈ τ.terms
    · simp [hkeep]
    · have hbound := deriv_fiber_omitted_pair_jet_decay T slot σ R Ls t hpq pr hpr
        H K tr Hs Ks trs τ hτ ha hc hkeep word i z hz Gtail Gsym (Kw (a + c))
        (hKw (a + c)) (fun u hu => hleft a ha u hu) (fun u hu => hright c hc u hu)
        (fun u hu => hweight a ha c hc u hu)
      simpa [hkeep, pairJet, pairConstant, decay, S] using hbound
  have hsum : ‖∑ a ∈ tr.truncation.terms, ∑ c ∈ trs.truncation.terms,
        if a + c ∈ τ.terms then 0 else pairJet a c‖ ≤
      (∑ a ∈ tr.truncation.terms, ∑ c ∈ trs.truncation.terms,
        if a + c ∈ τ.terms then 0 else pairConstant (a + c)) * decay := by
    calc
      _ ≤ ∑ a ∈ tr.truncation.terms,
            ‖∑ c ∈ trs.truncation.terms,
              if a + c ∈ τ.terms then 0 else pairJet a c‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ tr.truncation.terms,
            ∑ c ∈ trs.truncation.terms,
              ‖if a + c ∈ τ.terms then 0 else pairJet a c‖ := by
            apply Finset.sum_le_sum
            intro a _
            exact norm_sum_le _ _
      _ ≤ ∑ a ∈ tr.truncation.terms,
            ∑ c ∈ trs.truncation.terms,
              if a + c ∈ τ.terms then 0 else pairConstant (a + c) * decay := by
            apply Finset.sum_le_sum
            intro a ha
            apply Finset.sum_le_sum
            intro c hc
            exact hdropped a c ha hc
      _ = ∑ a ∈ tr.truncation.terms,
            ((∑ c ∈ trs.truncation.terms,
              if a + c ∈ τ.terms then 0 else pairConstant (a + c)) * decay) := by
            apply Finset.sum_congr rfl
            intro a _
            have hinner :
                (∑ c ∈ trs.truncation.terms,
                  if a + c ∈ τ.terms then 0 else pairConstant (a + c) * decay) =
                  (∑ c ∈ trs.truncation.terms,
                    if a + c ∈ τ.terms then 0 else pairConstant (a + c)) * decay := by
              calc
                _ = ∑ c ∈ trs.truncation.terms,
                    (if a + c ∈ τ.terms then 0 else pairConstant (a + c)) * decay := by
                      apply Finset.sum_congr rfl
                      intro c _
                      split_ifs <;> simp
                _ = _ := by rw [← Finset.sum_mul]
            exact hinner
      _ = (∑ a ∈ tr.truncation.terms, ∑ c ∈ trs.truncation.terms,
            if a + c ∈ τ.terms then 0 else pairConstant (a + c)) * decay := by
            rw [← Finset.sum_mul]
  simpa [pairJet, pairConstant, decay, S] using hsum

set_option maxHeartbeats 2000000 in
/-- One parent band, minus the fiber coordinate times the pair jets at each live
mixed-fiber point, decays at the output budget. Off the prefix the Leibniz jet is zero. -/
private theorem deriv_parent_band_live_pair_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) (hHs : Hs.Ready (A.test i).path z.re)
    (Gtail Gsym Bweight D : ℝ)
    (hChildTail : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
        t.prefixValues q word z -
      ∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
          t.prefixValues),
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          (((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms.attach,
              ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms.attach,
                ((wordSplits word).map fun uv =>
                  transitionWeightJet (E i) t.sign t.band (a.val + c.val) uv.1 z *
                    ((wordSplits uv.2).map fun vw =>
                      ((L i).raw t.sign
                        (PacketLabel.child t.band idx.val.1 a.val)).jet vw.1 z *
                        ((Ls i q hpq).raw t.sign
                          (PacketLabel.child t.band idx.val.2 c.val)).jet vw.2 z).sum).sum)
        else 0)‖ ≤
      (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
          t.prefixValues),
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          (2 : ℝ) ^ word.length *
            (‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
                (max 0 Ks +
                  derivExpansionRightConstant F t.band
                    (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms word Gsym
                    Bweight D) +
              ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
                derivExpansionSplitsConstant F t.band
                  (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms word Gtail
                  Bweight D *
                max 0 Ks)
        else 0)) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-t.budget * S)
  let Fiber :=
    RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc t.prefixValues
  let pairTerm (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℂ :=
    ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
      ∑ a ∈ (trAt pr hpr hpref hsym).truncation.terms.attach,
        ∑ c ∈ (trsAt pr hpr hpref hsym).truncation.terms.attach,
          ((wordSplits word).map fun uv =>
            transitionWeightJet (E i) t.sign t.band (a.val + c.val) uv.1 z *
              ((wordSplits uv.2).map fun vw =>
                ((L i).raw t.sign
                  (PacketLabel.child t.band pr.1 a.val)).jet vw.1 z *
                  ((Ls i q hpq).raw t.sign
                    (PacketLabel.child t.band pr.2 c.val)).jet vw.2 z).sum).sum
  let fiberConst (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℝ :=
    (2 : ℝ) ^ word.length *
      (‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
          (max 0 Ks +
            derivExpansionRightConstant F t.band
              (trsAt pr hpr hpref hsym).truncation.terms word Gsym Bweight D) +
        ‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
          derivExpansionSplitsConstant F t.band
            (trAt pr hpr hpref hsym).truncation.terms word Gtail Bweight D *
          max 0 Ks)
  suffices hmain :
      ‖dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
          t.prefixValues q word z -
        ∑ idx : Fiber,
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            pairTerm idx.val idx.property hlive.1 hlive.2
          else 0)‖ ≤
        (∑ idx : Fiber,
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            fiberConst idx.val idx.property hlive.1 hlive.2
          else 0)) * decay by
    dsimp only [Fiber, S, decay, pairTerm, fiberConst] at hmain
    exact hmain
  have hqband : q ∈ dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩ := by
    unfold dBandsAt
    refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr ?_, decide_eq_true ?_⟩
    · simp only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpq
    · exact hqj
  have hband := deriv_parent_band_jet_fiber T slot σ (L i) (fun r hr => Ls i r hr)
    (sign := t.sign) t.prefixValues q hqband word z
  have hband' :
      dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
          t.prefixValues q word z =
        ∑ idx : Fiber,
          dPairLeibnizAt T slot σ (sign := t.sign) (d := t.band.castSucc)
            (L i) (fun r hr => Ls i r hr) hpq hqj idx.val.1 idx.val.2 word z := by
    rw [hband]
  have hidx (idx : Fiber) :
      ‖dPairLeibnizAt T slot σ (sign := t.sign) (d := t.band.castSucc)
          (L i) (fun r hr => Ls i r hr) hpq hqj idx.val.1 idx.val.2 word z -
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          pairTerm idx.val idx.property hlive.1 hlive.2
        else 0)‖ ≤
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          fiberConst idx.val idx.property hlive.1 hlive.2
        else 0) * decay := by
    by_cases hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
        UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩
    · rw [dif_pos hlive, dif_pos hlive]
      have hdecay := deriv_fiber_leibniz_pair_decay (tailCover := tailCover) (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R L Ls t ht hpq hqj
        idx.val idx.property hlive.1 hlive.2 H K
        (trAt idx.val idx.property hlive.1 hlive.2) Hs Ks
        (trsAt idx.val idx.property hlive.1 hlive.2)
        word hword i z hz hH hHs Gtail Gsym Bweight D
        (fun a ha u hu => hChildTail idx.val idx.property hlive.1 hlive.2 a ha u hu)
        (fun a ha u hu => hChildSym idx.val idx.property hlive.1 hlive.2 a ha u hu)
        hWeight
      simpa only [pairTerm, fiberConst, decay, S] using hdecay
    · have hzero :
          dPairLeibnizAt T slot σ (sign := t.sign) (d := t.band.castSucc)
            (L i) (fun r hr => Ls i r hr) hpq hqj idx.val.1 idx.val.2 word z = 0 := by
        unfold dPairLeibnizAt
        rw [if_neg hlive]
      rw [hzero, dif_neg hlive, dif_neg hlive, sub_self, norm_zero, zero_mul]
  rw [hband']
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun idx _ => hidx idx)).trans ?_
  rw [← Finset.sum_mul]

set_option maxHeartbeats 2000000 in
/-- The fiber coordinate times the pairs outside the output truncation, summed over one
parent band, decays at the output budget. Off the prefix the term is zero. -/
private theorem deriv_parent_band_omitted_pair_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k)))
    (i : ι) (z : ℂ) (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (Gtail Gsym : ℝ) (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hleft : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hright : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ c ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 c)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hweight : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
        ∀ c ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u ∈ wordSplits word,
          ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
            Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
        t.prefixValues),
      (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
          UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
        ((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          ∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
            ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
              if a + c ∈ τ.terms then 0 else
                ((wordSplits word).map fun uv =>
                  transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
                    ((wordSplits uv.2).map fun vw =>
                      ((L i).raw t.sign
                        (PacketLabel.child t.band idx.val.1 a)).jet vw.1 z *
                        ((Ls i q hpq).raw t.sign
                          (PacketLabel.child t.band idx.val.2 c)).jet vw.2 z).sum).sum
      else 0)‖ ≤
      (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
          t.prefixValues),
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
            (∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
              ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                if a + c ∈ τ.terms then 0 else
                  (2 : ℝ) ^ word.length * Kw (a + c) *
                    ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym)))
        else 0)) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-t.budget * S)
  let Fiber :=
    RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc t.prefixValues
  let bareSum (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℂ :=
    ∑ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
      ∑ c ∈ (trsAt pr hpr hpref hsym).truncation.terms,
        if a + c ∈ τ.terms then 0 else
          ((wordSplits word).map fun uv =>
            transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
              ((wordSplits uv.2).map fun vw =>
                ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet vw.1 z *
                  ((Ls i q hpq).raw t.sign
                    (PacketLabel.child t.band pr.2 c)).jet vw.2 z).sum).sum
  let bareConst (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℝ :=
    ∑ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
      ∑ c ∈ (trsAt pr hpr hpref hsym).truncation.terms,
        if a + c ∈ τ.terms then 0 else
          (2 : ℝ) ^ word.length * Kw (a + c) *
            ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym))
  let omittedSum (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℂ :=
    ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) * bareSum pr hpr hpref hsym
  let omittedConst (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℝ :=
    ‖((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * bareConst pr hpr hpref hsym
  suffices hmain :
      ‖∑ idx : Fiber,
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          omittedSum idx.val idx.property hlive.1 hlive.2
        else 0)‖ ≤
        (∑ idx : Fiber,
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            omittedConst idx.val idx.property hlive.1 hlive.2
          else 0)) * decay by
    dsimp only [Fiber, S, decay, omittedSum, omittedConst, bareSum, bareConst] at hmain
    exact hmain
  have hidx (idx : Fiber) :
      ‖(if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
          UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
        omittedSum idx.val idx.property hlive.1 hlive.2
      else 0)‖ ≤
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          omittedConst idx.val idx.property hlive.1 hlive.2
        else 0) * decay := by
    by_cases hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
        UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩
    · rw [dif_pos hlive, dif_pos hlive]
      dsimp only [omittedSum, omittedConst]
      have hsum := deriv_fiber_omitted_pair_sum_decay T slot σ R Ls t hpq
        idx.val idx.property H K
        (trAt idx.val idx.property hlive.1 hlive.2) Hs Ks
        (trsAt idx.val idx.property hlive.1 hlive.2) τ hτ word i z hz
        Gtail Gsym Kw hKw
        (fun a ha u hu => hleft idx.val idx.property hlive.1 hlive.2 a ha u hu)
        (fun c hc u hu => hright idx.val idx.property hlive.1 hlive.2 c hc u hu)
        (fun a ha c hc u hu => hweight idx.val idx.property hlive.1 hlive.2 a ha c hc u hu)
      have hsum' :
          ‖bareSum idx.val idx.property hlive.1 hlive.2‖ ≤
            bareConst idx.val idx.property hlive.1 hlive.2 * decay := by
        simpa only [bareSum, bareConst, decay, S] using hsum
      calc
        ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            bareSum idx.val idx.property hlive.1 hlive.2‖ =
          ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
            ‖bareSum idx.val idx.property hlive.1 hlive.2‖ := norm_mul _ _
        _ ≤ ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
            (bareConst idx.val idx.property hlive.1 hlive.2 * decay) :=
          mul_le_mul_of_nonneg_left hsum' (norm_nonneg _)
        _ = (‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
            bareConst idx.val idx.property hlive.1 hlive.2) * decay := by
          rw [mul_assoc]
    · rw [dif_neg hlive, dif_neg hlive, norm_zero, zero_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun idx _ => hidx idx)).trans ?_
  rw [← Finset.sum_mul]

/-- The attached pair sum is the retained pairs plus the pairs outside the output truncation. -/
private theorem deriv_attach_pair_indicator_split
    (left right output : Finset ℝ) (jet : ℝ → ℝ → ℂ) :
    (∑ a ∈ left.attach, ∑ c ∈ right.attach, jet a.val c.val) =
      (∑ a ∈ left, ∑ c ∈ right, if a + c ∈ output then jet a c else 0) +
        (∑ a ∈ left, ∑ c ∈ right, if a + c ∈ output then 0 else jet a c) := by
  classical
  have hcoe :
      (∑ a ∈ left, ∑ c ∈ right, jet a c) =
        ∑ a ∈ left.attach, ∑ c ∈ right.attach, jet a.val c.val := by
    rw [← Finset.sum_attach (s := left)]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_attach (s := right)]
  have hterm (a c : ℝ) :
      jet a c =
        (if a + c ∈ output then jet a c else 0) +
          (if a + c ∈ output then 0 else jet a c) := by
    split_ifs <;> simp
  calc
    (∑ a ∈ left.attach, ∑ c ∈ right.attach, jet a.val c.val) =
        ∑ a ∈ left, ∑ c ∈ right, jet a c := hcoe.symm
    _ = ∑ a ∈ left, ∑ c ∈ right,
          ((if a + c ∈ output then jet a c else 0) +
            (if a + c ∈ output then 0 else jet a c)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        exact hterm a c
    _ = ∑ a ∈ left,
          ((∑ c ∈ right, if a + c ∈ output then jet a c else 0) +
            (∑ c ∈ right, if a + c ∈ output then 0 else jet a c)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_add_distrib]
    _ = (∑ a ∈ left, ∑ c ∈ right, if a + c ∈ output then jet a c else 0) +
          (∑ a ∈ left, ∑ c ∈ right, if a + c ∈ output then 0 else jet a c) := by
        rw [Finset.sum_add_distrib]

/-- Subtracting the retained part leaves the full-sum error plus the omitted part. -/
private theorem deriv_band_retained_rearrange (band allSum retainedSum omittedSum : ℂ)
    (h : allSum = retainedSum + omittedSum) :
    band - retainedSum = (band - allSum) + omittedSum := by
  rw [h]
  abel

set_option maxHeartbeats 2000000 in
/-- On one parent band, the coordinate times every fiber pair is the retained pairs
plus the pairs outside the output truncation. -/
private theorem deriv_parent_band_pair_sum_eq
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k)))
    (i : ι) (z : ℂ) :
    (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
        t.prefixValues),
      (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
          UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
        ((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
          ∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms.attach,
            ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms.attach,
              ((wordSplits word).map fun uv =>
                transitionWeightJet (E i) t.sign t.band (a.val + c.val) uv.1 z *
                  ((wordSplits uv.2).map fun vw =>
                    ((L i).raw t.sign
                      (PacketLabel.child t.band idx.val.1 a.val)).jet vw.1 z *
                      ((Ls i q hpq).raw t.sign
                        (PacketLabel.child t.band idx.val.2 c.val)).jet vw.2 z).sum).sum
      else 0)) =
      (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
          t.prefixValues),
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          ((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
              ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                if a + c ∈ τ.terms then
                  ((wordSplits word).map fun uv =>
                    transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
                      ((wordSplits uv.2).map fun vw =>
                        ((L i).raw t.sign
                          (PacketLabel.child t.band idx.val.1 a)).jet vw.1 z *
                          ((Ls i q hpq).raw t.sign
                            (PacketLabel.child t.band idx.val.2 c)).jet vw.2 z).sum).sum
                else 0
        else 0)) +
        (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            ((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
              ∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                  if a + c ∈ τ.terms then 0 else
                    ((wordSplits word).map fun uv =>
                      transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
                        ((wordSplits uv.2).map fun vw =>
                          ((L i).raw t.sign
                            (PacketLabel.child t.band idx.val.1 a)).jet vw.1 z *
                            ((Ls i q hpq).raw t.sign
                              (PacketLabel.child t.band idx.val.2 c)).jet vw.2 z).sum).sum
          else 0)) := by
  classical
  let Fiber :=
    RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc t.prefixValues
  let pairJet (pr : Space t.band.val × Space t.band.val) (a c : ℝ) : ℂ :=
    ((wordSplits word).map fun uv =>
      transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
        ((wordSplits uv.2).map fun vw =>
          ((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet vw.1 z *
            ((Ls i q hpq).raw t.sign
              (PacketLabel.child t.band pr.2 c)).jet vw.2 z).sum).sum
  let coeff (pr : Space t.band.val × Space t.band.val) : ℂ :=
    ((pr.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)
  let attachSum (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℂ :=
    ∑ a ∈ (trAt pr hpr hpref hsym).truncation.terms.attach,
      ∑ c ∈ (trsAt pr hpr hpref hsym).truncation.terms.attach,
        pairJet pr a.val c.val
  let retainedSum (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℂ :=
    ∑ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
      ∑ c ∈ (trsAt pr hpr hpref hsym).truncation.terms,
        if a + c ∈ τ.terms then pairJet pr a c else 0
  let omittedSum (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) : ℂ :=
    ∑ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
      ∑ c ∈ (trsAt pr hpr hpref hsym).truncation.terms,
        if a + c ∈ τ.terms then 0 else pairJet pr a c
  let allTerm (idx : Fiber) : ℂ :=
    if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
        UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
      coeff idx.val * attachSum idx.val idx.property hlive.1 hlive.2
    else 0
  let retainedTerm (idx : Fiber) : ℂ :=
    if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
        UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
      coeff idx.val * retainedSum idx.val idx.property hlive.1 hlive.2
    else 0
  let omittedTerm (idx : Fiber) : ℂ :=
    if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
        UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
      coeff idx.val * omittedSum idx.val idx.property hlive.1 hlive.2
    else 0
  suffices hmain :
      (∑ idx : Fiber, allTerm idx) =
        (∑ idx : Fiber, retainedTerm idx) + (∑ idx : Fiber, omittedTerm idx) by
    dsimp only [Fiber, allTerm, retainedTerm, omittedTerm, coeff, attachSum, retainedSum,
      omittedSum, pairJet] at hmain
    exact hmain
  have hidx (idx : Fiber) :
      allTerm idx = retainedTerm idx + omittedTerm idx := by
    by_cases hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
        UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩
    · dsimp only [allTerm, retainedTerm, omittedTerm]
      rw [dif_pos hlive, dif_pos hlive, dif_pos hlive]
      dsimp only [coeff, attachSum, retainedSum, omittedSum]
      rw [deriv_attach_pair_indicator_split
          (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms
          (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms
          τ.terms (pairJet idx.val),
        mul_add]
    · dsimp only [allTerm, retainedTerm, omittedTerm]
      rw [dif_neg hlive, dif_neg hlive, dif_neg hlive, zero_add]
  calc
    (∑ idx : Fiber, allTerm idx) =
        ∑ idx : Fiber, (retainedTerm idx + omittedTerm idx) := by
      apply Finset.sum_congr rfl
      intro idx _
      exact hidx idx
    _ = (∑ idx : Fiber, retainedTerm idx) + (∑ idx : Fiber, omittedTerm idx) :=
      Finset.sum_add_distrib

set_option maxHeartbeats 2000000 in
/-- One parent band, minus the pairs kept by the output truncation, decays at the output
budget. The error is the live-fiber Leibniz gap plus the omitted pairs. -/
private theorem deriv_parent_band_retained_pair_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) (hHs : Hs.Ready (A.test i).path z.re)
    (Gtail Gsym Bweight D : ℝ) (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hChildTail : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hweight : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
        ∀ c ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u ∈ wordSplits word,
          ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
            Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
        t.prefixValues q word z -
      ∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
          t.prefixValues),
        (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
            UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
          ((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
            ∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
              ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                if a + c ∈ τ.terms then
                  ((wordSplits word).map fun uv =>
                    transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z *
                      ((wordSplits uv.2).map fun vw =>
                        ((L i).raw t.sign
                          (PacketLabel.child t.band idx.val.1 a)).jet vw.1 z *
                          ((Ls i q hpq).raw t.sign
                            (PacketLabel.child t.band idx.val.2 c)).jet vw.2 z).sum).sum
                else 0
        else 0)‖ ≤
      ((∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            (2 : ℝ) ^ word.length *
              (‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
                  (max 0 Ks +
                    derivExpansionRightConstant F t.band
                      (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms word Gsym
                      Bweight D) +
                ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
                  derivExpansionSplitsConstant F t.band
                    (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms word Gtail
                    Bweight D *
                  max 0 Ks)
          else 0)) +
        (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
              (∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                  if a + c ∈ τ.terms then 0 else
                    (2 : ℝ) ^ word.length * Kw (a + c) *
                      ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym)))
          else 0))) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hsum := deriv_parent_band_pair_sum_eq T slot σ R L Ls t hpq hqj
    H K trAt Hs Ks trsAt τ word i z
  have hlive := deriv_parent_band_live_pair_decay (tailCover := tailCover) (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R L Ls t ht hpq hqj
    H K trAt Hs Ks trsAt word hword i z hz hH hHs Gtail Gsym Bweight D
    hChildTail hChildSym hWeight
  have homit := deriv_parent_band_omitted_pair_decay T slot σ R L Ls t hpq hqj
    H K trAt Hs Ks trsAt τ hτ word i z hz Gtail Gsym Kw hKw
    hChildTail hChildSym hweight
  have hrearr := deriv_band_retained_rearrange
    (dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
      t.prefixValues q word z) _ _ _ hsum
  rw [hrearr]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hlive homit).trans ?_
  rw [add_mul]

set_option maxHeartbeats 2000000 in
/-- One parent band, minus one earlier band of the output children, decays at the
output budget. -/
private theorem deriv_parent_band_earlier_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {q : Fin m} (hpq : p ≤ q) (hqj : q < t.band)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trsAt : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩ Hs Ks)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) (hHs : Hs.Ready (A.test i).path z.re)
    (Gtail Gsym Bweight D : ℝ) (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hChildTail : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u, List.Sublist u word →
        ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
          Real.exp ((1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gsym))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hweight : ∀ (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt pr hpr hpref hsym).truncation.terms,
        ∀ c ∈ (trsAt pr hpr hpref hsym).truncation.terms, ∀ u ∈ wordSplits word,
          ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
            Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
        t.prefixValues q word z -
      (∑ e ∈ τ.terms,
        ∑ u : RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily (symAtlas T.atlas σ q) q 0) t.sign (nextLevel t.band)
            (Fin.snoc t.prefixValues e),
          if hboth : UnderPrefix p π ⟨nextLevel t.band, u.val.1⟩ ∧
              UnderPrefix q 0 ⟨nextLevel t.band, u.val.2⟩ then
            ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
              derivTransition_wordConvolution
                (fun w => transitionWeightJet (E i) t.sign t.band e w z)
                (derivTransition_wordConvolution
                  (fun w => ((L i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet w z)
                  (fun w => ((Ls i q hpq).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet w z))
                word
          else 0)‖ ≤
      ((∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            (2 : ℝ) ^ word.length *
              (‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
                  (max 0 Ks +
                    derivExpansionRightConstant F t.band
                      (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms word Gsym
                      Bweight D) +
                ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
                  derivExpansionSplitsConstant F t.band
                    (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms word Gtail
                    Bweight D *
                  max 0 Ks)
          else 0)) +
        (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
              (∑ a ∈ (trAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                ∑ c ∈ (trsAt idx.val idx.property hlive.1 hlive.2).truncation.terms,
                  if a + c ∈ τ.terms then 0 else
                    (2 : ℝ) ^ word.length * Kw (a + c) *
                      ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym)))
          else 0))) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hpairs := deriv_earlier_band_eq_retained_pairs T slot σ R L Ls t hpq hqj τ hτ
    H K trAt Hs Ks trsAt i word z
  have hdecay := deriv_parent_band_retained_pair_decay (tailCover := tailCover) (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R L Ls t ht hpq hqj
    H K trAt Hs Ks trsAt τ hτ word hword i z hz hH hHs Gtail Gsym Bweight D Kw hKw
    hChildTail hChildSym hWeight hweight
  exact hpairs.symm ▸ hdecay

/-- A list sum and a finset sum of a complex value commute. -/
private theorem deriv_list_sum_finset_comm {α β : Type*}
    (l : List α) (s : Finset β) (f : α → β → ℂ) :
    (l.map fun x => ∑ y ∈ s, f x y).sum =
      ∑ y ∈ s, (l.map fun x => f x y).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- A difference of list sums is the list of differences. -/
private theorem deriv_list_map_sub {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    abel_nf

/-- A constant factor passes through a list sum. -/
private theorem deriv_list_map_mul_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A pointwise bound passes through a list sum. -/
private theorem deriv_list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

set_option maxHeartbeats 2000000 in
/-- One output child on one earlier band, before the band membership is opened. -/
private def derivEarlierBandPiece
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (i : ι) (z : ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (q : Fin m) (e : ℝ) : ℂ :=
  if hq : p ≤ q then
    if hqj : q.val < t.band.val then
      if hql : q.val < (nextLevel t.band).val then
        ∑ u : RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign (nextLevel t.band)
            (Fin.snoc t.prefixValues e),
          if hboth : UnderPrefix p π ⟨nextLevel t.band, u.val.1⟩ ∧
              UnderPrefix q 0 ⟨nextLevel t.band, u.val.2⟩ then
            ((Fin.init u.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ) *
              derivTransition_wordConvolution
                (fun w => transitionWeightJet (E i) t.sign t.band e w z)
                (derivTransition_wordConvolution
                  (fun w => ((L i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet w z)
                  (fun w => ((Ls i q hq).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet w z))
                word
          else 0
      else 0
    else 0
  else 0

set_option maxHeartbeats 2000000 in
/-- The earlier bands of the output children are the list of those bands. -/
private theorem deriv_earlier_child_bands_eq_band_list
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (i : ι) (z : ℂ) :
    (∑ e ∈ τ.terms,
      derivTransition_wordConvolution
        (fun r => transitionWeightJet (E i) t.sign t.band e r z)
        (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
            (Fin.snoc t.prefixValues e) q v z).sum) word) =
      ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
        ∑ e ∈ τ.terms, derivEarlierBandPiece T slot σ R L Ls t i z word q e).sum := by
  refine (Finset.sum_congr rfl ?_).trans
    (deriv_list_sum_finset_comm
      (dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩) τ.terms
      (fun q e => derivEarlierBandPiece T slot σ R L Ls t i z word q e)).symm
  intro e _
  dsimp only [derivEarlierBandPiece]
  exact deriv_snoc_earlier_bands_sum T slot σ (L i) (fun q h => Ls i q h)
    (sign := t.sign) t.band t.prefixValues e
    (fun w => transitionWeightJet (E i) t.sign t.band e w z) word z

set_option maxHeartbeats 2000000 in
/-- The constant of one parent band minus the earlier band of the output children.
A band outside the parent list contributes nothing. -/
private def derivParentBandEarlierCoeff
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : ∀ (q : Fin m) (hpq : p ≤ q), RateThreshold m)
    (Ks : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (trsAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
        (Hs q hpq) (Ks q hpq))
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k)))
    (Gtail : ℝ) (Gsym : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (Bweight D : ℝ) (Kw : ℝ → ℝ) (q : Fin m) : ℝ :=
  if hpq : p ≤ q then
    if hqj : q.val < t.band.val then
      ((∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            (2 : ℝ) ^ word.length *
              (‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ * max 0 K *
                  (max 0 (Ks q hpq) +
                    derivExpansionRightConstant F t.band
                      (trsAt q hpq hqj idx.val idx.property hlive.1 hlive.2).truncation.terms
                      word (Gsym q hpq) Bweight D) +
                ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
                  derivExpansionSplitsConstant F t.band
                    (trAt q hpq hqj idx.val idx.property hlive.1 hlive.2).truncation.terms
                    word Gtail Bweight D *
                  max 0 (Ks q hpq))
          else 0)) +
        (∑ idx : (RawProductIndex (weightFamily T.atlas p π q)
            (prefixFamily ((symAtlas T.atlas σ) q) q 0) t.sign t.band.castSucc
            t.prefixValues),
          (if hlive : UnderPrefix p π ⟨t.band.castSucc, idx.val.1⟩ ∧
              UnderPrefix q 0 ⟨t.band.castSucc, idx.val.2⟩ then
            ‖((idx.val.1 ⟨q.val, hqj⟩ : ℝ) : ℂ)‖ *
              (∑ a ∈ (trAt q hpq hqj idx.val idx.property hlive.1 hlive.2).truncation.terms,
                ∑ c ∈ (trsAt q hpq hqj idx.val idx.property hlive.1 hlive.2).truncation.terms,
                  if a + c ∈ τ.terms then 0 else
                    (2 : ℝ) ^ word.length * Kw (a + c) *
                      ((2 : ℝ) ^ word.length * Real.exp (Gtail + Gsym q hpq)))
          else 0)))
    else 0
  else 0

set_option maxHeartbeats 4000000 in
/-- One parent band on the output list, minus that band of the output children, decays
at the output budget. -/
private theorem deriv_parent_band_mem_earlier_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : ∀ (q : Fin m) (hpq : p ≤ q), RateThreshold m)
    (Ks : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (trsAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
        (Hs q hpq) (Ks q hpq))
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (hHs : ∀ (q : Fin m) (hpq : p ≤ q), (Hs q hpq).Ready (A.test i).path z.re)
    (Gtail : ℝ) (Gsym : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (Bweight D : ℝ) (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hChildTail : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ u, List.Sublist u word →
          ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ u, List.Sublist u word →
          ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
                Gsym q hpq))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hweight : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ c ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
          ∀ u ∈ wordSplits word,
            ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
              Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    {q : Fin m} (hqmem : q ∈ dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩) :
    ‖dBandJetAt T slot σ (L i) (fun r hr => Ls i r hr) t.sign t.band.castSucc
        t.prefixValues q word z -
      ∑ e ∈ τ.terms, derivEarlierBandPiece T slot σ R L Ls t i z word q e‖ ≤
      derivParentBandEarlierCoeff T slot σ R L Ls t H K trAt Hs Ks trsAt τ word
        Gtail Gsym Bweight D Kw q *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨hpq, hlt⟩ := dMem_bandsAt (p := p) hqmem
  have hfst : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = t.band.castSucc := rfl
  have hval : (t.band.castSucc).val = t.band.val := rfl
  have hqj : q.val < t.band.val := hval ▸ hfst ▸ hlt
  have hEq : (nextLevel t.band).val = t.band.val + 1 := rfl
  have hql : q.val < (nextLevel t.band).val := hEq.symm ▸ Nat.lt_succ_of_lt hqj
  have hdecay := deriv_parent_band_earlier_decay (tailCover := tailCover) (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R L Ls t ht hpq hqj
    H K (trAt q hpq hqj) (Hs q hpq) (Ks q hpq) (trsAt q hpq hqj) τ hτ word hword i z hz
    hH (hHs q hpq) Gtail (Gsym q hpq) Bweight D Kw hKw
    (hChildTail q hpq hqj) (hChildSym q hpq hqj) hWeight (hweight q hpq hqj)
  dsimp only [derivEarlierBandPiece, derivParentBandEarlierCoeff]
  simp_rw [dif_pos hpq, dif_pos hqj, dif_pos hql]
  exact hdecay

set_option maxHeartbeats 4000000 in
/-- The parent bands minus the earlier bands of the output children decay at the output
budget. The subtracted sum is the earlier-band term of the output remainder. -/
private theorem deriv_parent_bands_earlier_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (H : RateThreshold m) (K : ℝ)
    (trAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (Hs : ∀ (q : Fin m) (hpq : p ≤ q), RateThreshold m)
    (Ks : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (trsAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
        (Hs q hpq) (Ks q hpq))
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (hHs : ∀ (q : Fin m) (hpq : p ≤ q), (Hs q hpq).Ready (A.test i).path z.re)
    (Gtail : ℝ) (Gsym : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (Bweight D : ℝ) (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hChildTail : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ u, List.Sublist u word →
          ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ u, List.Sublist u word →
          ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
                Gsym q hpq))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hweight : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ c ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
          ∀ u ∈ wordSplits word,
            ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
              Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
            t.prefixValues q word z).sum -
        (∑ e ∈ τ.terms,
          derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band e r z)
            (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
                (Fin.snoc t.prefixValues e) q v z).sum) word)‖ ≤
      ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
        derivParentBandEarlierCoeff T slot σ R L Ls t H K trAt Hs Ks trsAt τ word
          Gtail Gsym Bweight D Kw q).sum *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let bands := dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩
  let parent (q : Fin m) : ℂ :=
    dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
      t.prefixValues q word z
  let piece (q : Fin m) : ℂ :=
    ∑ e ∈ τ.terms, derivEarlierBandPiece T slot σ R L Ls t i z word q e
  let coeff (q : Fin m) : ℝ :=
    derivParentBandEarlierCoeff T slot σ R L Ls t H K trAt Hs Ks trsAt τ word
      Gtail Gsym Bweight D Kw q
  let decay := Real.exp (-t.budget *
    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)
  have halg := deriv_earlier_child_bands_eq_band_list T slot σ R L Ls t τ word i z
  have hsub := deriv_list_map_sub bands parent piece
  have hdiff := halg.symm ▸ hsub
  have hnorm := hdiff.symm ▸ norm_list_sum_le_map bands (fun q => parent q - piece q)
  have hpoint : ∀ q ∈ bands, ‖parent q - piece q‖ ≤ coeff q * decay := by
    intro q hq
    dsimp only [bands, parent, piece, coeff, decay]
    exact deriv_parent_band_mem_earlier_decay (tailCover := tailCover) (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R L Ls t ht H K trAt Hs Ks trsAt τ hτ
      word hword i z hz hH hHs Gtail Gsym Bweight D Kw hKw hChildTail hChildSym hWeight
      hweight hq
  have hsumle := deriv_list_map_sum_le bands (fun q => ‖parent q - piece q‖)
    (fun q => coeff q * decay) hpoint
  have hmul := deriv_list_map_mul_const bands coeff decay
  exact (hnorm.trans hsumle).trans (le_of_eq hmul)

/-- A word convolution is at most the split count times the two factor bounds. -/
private theorem derivTransition_wordConvolution_norm_le
    {d : ℕ} (word : List (ComplexDerivativeSlot d))
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (Kf Kg : ℝ) (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg)
    (hf : ∀ uv ∈ wordSplits word, ‖f uv.1‖ ≤ Kf)
    (hg : ∀ uv ∈ wordSplits word, ‖g uv.2‖ ≤ Kg) :
    ‖derivTransition_wordConvolution f g word‖ ≤
      (2 : ℝ) ^ word.length * Kf * Kg := by
  unfold derivTransition_wordConvolution
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
      ((wordSplits word).map fun uv => ‖f uv.1 * g uv.2‖)
      (Kf * Kg) (by
        intro x hx
        obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hx
        have hmul : ‖f uv.1‖ * ‖g uv.2‖ ≤ Kf * Kg := by
          nlinarith [hf uv huv, hg uv huv, hKf, hKg,
            norm_nonneg (f uv.1), norm_nonneg (g uv.2)]
        rwa [norm_mul])
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc] using h

/-- A convolution of an inner convolution is at most the square of the split count
times the three factor bounds. The inner factors are read on splits of the left subword. -/
private theorem derivTransition_wordConvolution_comp_norm_le
    {d : ℕ} (word : List (ComplexDerivativeSlot d))
    (A R B : List (ComplexDerivativeSlot d) → ℂ)
    (KA KR KB : ℝ) (hKA : 0 ≤ KA) (hKR : 0 ≤ KR) (hKB : 0 ≤ KB)
    (hA : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1, ‖A st.1‖ ≤ KA)
    (hR : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1, ‖R st.2‖ ≤ KR)
    (hB : ∀ uv ∈ wordSplits word, ‖B uv.2‖ ≤ KB) :
    ‖derivTransition_wordConvolution (derivTransition_wordConvolution A R) B word‖ ≤
      (2 : ℝ) ^ (2 * word.length) * KA * KR * KB := by
  have hKf : 0 ≤ (2 : ℝ) ^ word.length * (KA * KR) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg hKA hKR)
  have hf : ∀ uv ∈ wordSplits word,
      ‖derivTransition_wordConvolution A R uv.1‖ ≤
        (2 : ℝ) ^ word.length * (KA * KR) := by
    intro uv huv
    have hinner := derivTransition_wordConvolution_norm_le uv.1 A R KA KR hKA hKR
      (fun st hst => hA uv huv st hst) (fun st hst => hR uv huv st hst)
    have hlen : uv.1.length ≤ word.length :=
      List.Sublist.length_le (wordSplits_sublist word uv huv).1
    have hpow : (2 : ℝ) ^ uv.1.length ≤ (2 : ℝ) ^ word.length :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlen
    calc
      ‖derivTransition_wordConvolution A R uv.1‖ ≤
          (2 : ℝ) ^ uv.1.length * KA * KR := hinner
      _ = (2 : ℝ) ^ uv.1.length * (KA * KR) := by ring
      _ ≤ (2 : ℝ) ^ word.length * (KA * KR) :=
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hKA hKR)
  have houter := derivTransition_wordConvolution_norm_le word
    (derivTransition_wordConvolution A R) B
    ((2 : ℝ) ^ word.length * (KA * KR)) KB hKf hKB hf hB
  calc
    ‖derivTransition_wordConvolution (derivTransition_wordConvolution A R) B word‖ ≤
        (2 : ℝ) ^ word.length * ((2 : ℝ) ^ word.length * (KA * KR)) * KB := houter
    _ = ((2 : ℝ) ^ word.length * (2 : ℝ) ^ word.length) * (KA * KR) * KB := by ring
    _ = (2 : ℝ) ^ (word.length + word.length) * (KA * KR) * KB := by rw [← pow_add]
    _ = (2 : ℝ) ^ (2 * word.length) * KA * KR * KB := by ring

/-- A subword of an output derivative is a symbol-request derivative, and the symbol
remainder there decays at the output budget. -/
private theorem deriv_symbol_remainder_subword_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) :
    ‖trs.remainder i v z‖ ≤
      max 0 K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let Lbound := childLowerBound T.atlas.tree t.sign t.band t.prefixValues
  have hS : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hvSym : v ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R).derivatives :=
    sub_derivative_symbol T slot σ R hword hv
  have hvS : v ∈ (requestedTailRequest t.band
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).derivatives :=
    (symbol_derivatives_eq T slot σ t.band R).symm ▸ hvSym
  have hlow := trs.estimate i v hvS z
    ⟨(A.test i).mem_ownerRegion_onTail (Ls i t.band hp).room t.sign t.band .fringe bandStart hz,
      bandStart.le, hH⟩
  have hmax : 0 ≤ max 0 K := le_max_left _ _
  have hKle : K ≤ max 0 K := le_max_right _ _
  have hexp : 0 ≤ Real.exp (-lowBudget t.budget Lbound * S) := Real.exp_nonneg _
  have hstep : K * Real.exp (-lowBudget t.budget Lbound * S) ≤
      max 0 K * Real.exp (-lowBudget t.budget Lbound * S) :=
    mul_le_mul_of_nonneg_right hKle hexp
  have hdecay := deriv_lowBudget_decay_le t.budget Lbound S (max 0 K) hS hmax
  exact hlow.trans (hstep.trans hdecay)

/-- The symbol-remainder convolution decays at the output budget once the phase jet
and the outer factor are bounded on the splits of the word. -/
private theorem deriv_symbol_remainder_convolution_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (phase outer : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (KA KB : ℝ) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (hphase : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1, ‖phase st.1‖ ≤ KA)
    (houter : ∀ uv ∈ wordSplits word, ‖outer uv.2‖ ≤ KB) :
    ‖derivTransition_wordConvolution
        (derivTransition_wordConvolution phase (fun v => trs.remainder i v z)) outer word‖ ≤
      (2 : ℝ) ^ (2 * word.length) * KA * max 0 K * KB *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let KR := max 0 K * Real.exp (-t.budget * S)
  have hKR : 0 ≤ KR := mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)
  have hrem : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1,
      ‖trs.remainder i st.2 z‖ ≤ KR := by
    intro uv huv st hst
    have hsub : List.Sublist st.2 word :=
      (wordSplits_sublist uv.1 st hst).2.trans (wordSplits_sublist word uv huv).1
    simpa [KR, S] using
      deriv_symbol_remainder_subword_decay (bandStart := bandStart) T slot σ R Ls t hp H K trs word hword st.2 hsub
        i z hz hH
  have hcomp := derivTransition_wordConvolution_comp_norm_le word phase
    (fun v => trs.remainder i v z) outer KA KR KB hKA hKR hKB hphase hrem houter
  calc
    ‖derivTransition_wordConvolution
        (derivTransition_wordConvolution phase (fun v => trs.remainder i v z)) outer word‖ ≤
        (2 : ℝ) ^ (2 * word.length) * KA * KR * KB := hcomp
    _ = (2 : ℝ) ^ (2 * word.length) * KA * max 0 K * KB * Real.exp (-t.budget * S) := by
      dsimp [KR]
      ring

/-- The constant tail exponent factors out of the phase jet, and the rest is the transition weight. -/
private theorem deriv_scaled_phase_jet_norm_le
    {W : PacketRequest m n k b} {T₀ : PacketTest F n b W}
    {E : PacketEvaluation C T₀}
    (sign : Bool) (j : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T₀.geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T₀.input z ∈ (C.logarithm sign j j).domain rate)
    (htag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx : T₀.input z ∈ U)
    (hUrate : U ⊆ (C.logarithm sign j j).domain rate)
    (word : List (ComplexDerivativeSlot (n + k)))
    {Kw : ℝ} (hweight : ‖transitionWeightJet E sign j c word z‖ ≤ Kw) :
    ‖complexIndependentJet word (fun y =>
      (c : ℂ) * Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value rate y))) (T₀.input z)‖ ≤
      ‖(c : ℂ)‖ * Kw := by
  let Λ := (C.logarithm sign j j).value rate
  have hΛ : ContDiffOn ℝ (⊤ : ℕ∞) Λ U :=
    ((C.logarithm sign j j).smooth rate).mono hUrate
  rw [deriv_scaled_phase_jet_factor Λ U hU hΛ c c (T₀.input z) hx word]
  rw [← deriv_transitionWeightJet_eq_rateRepresentative sign j c z hz rate hrate htag word]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hweight (norm_nonneg _)

/-- One retained tail child's symbol-remainder convolution decays at the output budget.
The phase is the scaled transition weight, and the outer factor is bounded on splits. -/
private theorem deriv_tail_symbol_remainder_one_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hrate : (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate)
    (htag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (Kw KB : ℝ) (hKw : 0 ≤ Kw) (hKB : 0 ≤ KB)
    (hweight : ∀ w, List.Sublist w word →
      ‖transitionWeightJet (E i) t.sign t.band c w z‖ ≤ Kw)
    (childJet : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (hchild : ∀ uv ∈ wordSplits word, ‖childJet uv.2‖ ≤ KB) :
    ‖derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => trs.remainder i v z))
        childJet word‖ ≤
      (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let phase : List (ComplexDerivativeSlot (n + k)) → ℂ := fun p =>
    complexIndependentJet p (fun y =>
      (c : ℂ) * Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
      ((A.test i).input z)
  let KA := ‖(c : ℂ)‖ * Kw
  have hKA : 0 ≤ KA := mul_nonneg (norm_nonneg _) hKw
  have hphase : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1, ‖phase st.1‖ ≤ KA := by
    intro uv huv st hst
    have hsub : List.Sublist st.1 word :=
      (wordSplits_sublist uv.1 st hst).1.trans (wordSplits_sublist word uv huv).1
    have hjet := deriv_scaled_phase_jet_norm_le t.sign t.band c z hz.1 rate hrate htag
      U hU hx hUrate st.1 (hweight st.1 hsub)
    simpa [phase, KA] using hjet
  simpa [phase, KA] using
    deriv_symbol_remainder_convolution_decay (bandStart := bandStart) T slot σ R Ls t hp H K trs word hword i z hz hH
      phase childJet KA KB hKA hKB hphase hchild

/-- A sum of terms that each decay at the output budget decays with the sum of the constants. -/
private theorem deriv_exp_sum_decay
    (s : Finset ℝ) (f : ℝ → ℂ) (bound : ℝ → ℝ) (budget S : ℝ)
    (hterm : ∀ c ∈ s, ‖f c‖ ≤ bound c * Real.exp (-budget * S)) :
    ‖∑ c ∈ s, f c‖ ≤ (∑ c ∈ s, bound c) * Real.exp (-budget * S) := by
  calc
    ‖∑ c ∈ s, f c‖ ≤ ∑ c ∈ s, ‖f c‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ s, bound c * Real.exp (-budget * S) := Finset.sum_le_sum hterm
    _ = (∑ c ∈ s, bound c) * Real.exp (-budget * S) := by rw [← Finset.sum_mul]

/-- A subword of an output derivative is a symbol-request derivative, and the symbol
remainder there keeps the lowered symbol budget. -/
private theorem deriv_symbol_remainder_subword_low_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re) :
    ‖trs.remainder i v z‖ ≤
      max 0 K * Real.exp (-lowBudget t.budget
        (childLowerBound T.atlas.tree t.sign t.band t.prefixValues) *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let Lbound := childLowerBound T.atlas.tree t.sign t.band t.prefixValues
  have hvSym : v ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R).derivatives :=
    sub_derivative_symbol T slot σ R hword hv
  have hvS : v ∈ (requestedTailRequest t.band
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R)).derivatives :=
    (symbol_derivatives_eq T slot σ t.band R).symm ▸ hvSym
  have hlow := trs.estimate i v hvS z
    ⟨(A.test i).mem_ownerRegion_onTail (Ls i t.band hp).room t.sign t.band .fringe bandStart hz,
      bandStart.le, hH⟩
  have hKle : K ≤ max 0 K := le_max_right _ _
  have hexp : 0 ≤ Real.exp (-lowBudget t.budget Lbound * S) := Real.exp_nonneg _
  have hstep : K * Real.exp (-lowBudget t.budget Lbound * S) ≤
      max 0 K * Real.exp (-lowBudget t.budget Lbound * S) :=
    mul_le_mul_of_nonneg_right hKle hexp
  simpa [S, Lbound] using hlow.trans hstep

/-- The symbol-remainder convolution keeps the lowered symbol budget once the phase jet
and the outer factor are bounded on the splits of the word. -/
private theorem deriv_symbol_remainder_convolution_low_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (phase outer : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (KA KB : ℝ) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (hphase : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1, ‖phase st.1‖ ≤ KA)
    (houter : ∀ uv ∈ wordSplits word, ‖outer uv.2‖ ≤ KB) :
    ‖derivTransition_wordConvolution
        (derivTransition_wordConvolution phase (fun v => trs.remainder i v z)) outer word‖ ≤
      (2 : ℝ) ^ (2 * word.length) * KA * max 0 K * KB *
        Real.exp (-lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let Lbound := childLowerBound T.atlas.tree t.sign t.band t.prefixValues
  let KR := max 0 K * Real.exp (-lowBudget t.budget Lbound * S)
  have hKR : 0 ≤ KR := mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)
  have hrem : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1,
      ‖trs.remainder i st.2 z‖ ≤ KR := by
    intro uv huv st hst
    have hsub : List.Sublist st.2 word :=
      (wordSplits_sublist uv.1 st hst).2.trans (wordSplits_sublist word uv huv).1
    simpa [KR, S, Lbound] using
      deriv_symbol_remainder_subword_low_decay (bandStart := bandStart) T slot σ R Ls t hp H K trs word hword st.2 hsub
        i z hz hH
  have hcomp := derivTransition_wordConvolution_comp_norm_le word phase
    (fun v => trs.remainder i v z) outer KA KR KB hKA hKR hKB hphase hrem houter
  calc
    ‖derivTransition_wordConvolution
        (derivTransition_wordConvolution phase (fun v => trs.remainder i v z)) outer word‖ ≤
        (2 : ℝ) ^ (2 * word.length) * KA * KR * KB := hcomp
    _ = (2 : ℝ) ^ (2 * word.length) * KA * max 0 K * KB *
        Real.exp (-lowBudget t.budget Lbound * S) := by
      dsimp [KR]
      ring
    _ = _ := by simp [S, Lbound]

/-- The lowered budget pays a phase loss and a child growth that together are at most one,
down to the output budget, once the exponent is at least the child lower bound. -/
private theorem deriv_lowBudget_phase_child_exp_le
    (M L c ηw ηc S : ℝ) (hL : L ≤ c) (hS : 0 ≤ S) (hη : ηw + ηc ≤ 1) :
    Real.exp ((-(c - ηw) - lowBudget M L + ηc) * S) ≤ Real.exp (-M * S) := by
  have hgap : 0 ≤ c - min 0 L := by
    linarith [hL, min_le_right (0 : ℝ) L]
  have hcoef : -(c - ηw) - lowBudget M L + ηc ≤ -M := by
    unfold lowBudget
    have hM : M ≤ max 0 M := le_max_right _ _
    nlinarith [hgap, hη, hM]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef hS)

set_option maxHeartbeats 2000000 in
/-- One tail child's symbol-remainder convolution decays at the output budget.
The lowered symbol budget pays the phase loss and the child growth. -/
private theorem deriv_tail_symbol_remainder_one_paid_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (c η : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hrate : (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate)
    (htag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hc : childLowerBound T.atlas.tree t.sign t.band t.prefixValues ≤ c)
    (hη : η + η ≤ 1)
    (Kw KB : ℝ) (hKw : 0 ≤ Kw) (hKB : 0 ≤ KB)
    (hweight : ∀ w, List.Sublist w word →
      ‖transitionWeightJet (E i) t.sign t.band c w z‖ ≤
        Kw * Real.exp (-(c - η) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (childJet : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (hchild : ∀ uv ∈ wordSplits word, ‖childJet uv.2‖ ≤
      KB * Real.exp (η *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => trs.remainder i v z))
        childJet word‖ ≤
      (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let Lbound := childLowerBound T.atlas.tree t.sign t.band t.prefixValues
  let phase : List (ComplexDerivativeSlot (n + k)) → ℂ := fun p =>
    complexIndependentJet p (fun y =>
      (c : ℂ) * Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
      ((A.test i).input z)
  let KA := ‖(c : ℂ)‖ * Kw * Real.exp (-(c - η) * S)
  let KB' := KB * Real.exp (η * S)
  have hS : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hKA : 0 ≤ KA :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hKw) (Real.exp_nonneg _)
  have hKB' : 0 ≤ KB' := mul_nonneg hKB (Real.exp_nonneg _)
  have hphase : ∀ uv ∈ wordSplits word, ∀ st ∈ wordSplits uv.1, ‖phase st.1‖ ≤ KA := by
    intro uv huv st hst
    have hsub : List.Sublist st.1 word :=
      (wordSplits_sublist uv.1 st hst).1.trans (wordSplits_sublist word uv huv).1
    have hw := hweight st.1 hsub
    have hjet := deriv_scaled_phase_jet_norm_le t.sign t.band c z hz.1 rate hrate htag
      U hU hx hUrate st.1 hw
    calc
      ‖phase st.1‖ ≤ ‖(c : ℂ)‖ * (Kw * Real.exp (-(c - η) * S)) := by
        simpa [phase, S] using hjet
      _ = KA := by
        dsimp [KA]
        ring
  have houter : ∀ uv ∈ wordSplits word, ‖childJet uv.2‖ ≤ KB' := by
    intro uv huv
    simpa [KB', S] using hchild uv huv
  have hlow := deriv_symbol_remainder_convolution_low_decay (bandStart := bandStart) T slot σ R Ls t hp H K trs
    word hword i z hz hH phase childJet KA KB' hKA hKB' hphase houter
  have hlow' :
      ‖derivTransition_wordConvolution
          (derivTransition_wordConvolution phase (fun v => trs.remainder i v z))
          childJet word‖ ≤
        (2 : ℝ) ^ (2 * word.length) * KA * max 0 K * KB' *
          Real.exp (-lowBudget t.budget Lbound * S) := by
    simpa [S, Lbound] using hlow
  have hexpMul :
      Real.exp (-(c - η) * S) * Real.exp (η * S) *
        Real.exp (-lowBudget t.budget Lbound * S) =
      Real.exp ((-(c - η) - lowBudget t.budget Lbound + η) * S) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hconst : 0 ≤ (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (norm_nonneg _) hKw))
        (le_max_left _ _))
      hKB
  have hcalc :
      ‖derivTransition_wordConvolution
          (derivTransition_wordConvolution phase (fun v => trs.remainder i v z))
          childJet word‖ ≤
        (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB *
          Real.exp (-t.budget * S) := by
    calc
      ‖derivTransition_wordConvolution
          (derivTransition_wordConvolution phase (fun v => trs.remainder i v z))
          childJet word‖ ≤
          (2 : ℝ) ^ (2 * word.length) * KA * max 0 K * KB' *
            Real.exp (-lowBudget t.budget Lbound * S) := hlow'
      _ = (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB *
          (Real.exp (-(c - η) * S) * Real.exp (η * S) *
            Real.exp (-lowBudget t.budget Lbound * S)) := by
        dsimp [KA, KB']
        ring
      _ = (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB *
          Real.exp ((-(c - η) - lowBudget t.budget Lbound + η) * S) := by
        rw [hexpMul]
      _ ≤ (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw) * max 0 K * KB *
          Real.exp (-t.budget * S) := by
        apply mul_le_mul_of_nonneg_left _ hconst
        exact deriv_lowBudget_phase_child_exp_le t.budget Lbound c η η S hc hS hη
  simpa [phase, S] using hcalc

set_option maxHeartbeats 2000000 in
/-- The symbol-remainder convolutions of a finite set of tail children decay together
at the output budget. -/
private theorem deriv_tail_symbol_remainder_family_paid_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (t : TransitionRequest m) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ H K)
    (s : Finset ℝ)
    (hchildren : ∀ c ∈ s, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (η : ℝ) (hη : η + η ≤ 1)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (i : ι) (z : ℂ) (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hH : H.Ready (A.test i).path z.re)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hrate : (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate)
    (htag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (Kw KB : ℝ → ℝ)
    (hKw : ∀ c ∈ s, 0 ≤ Kw c) (hKB : ∀ c ∈ s, 0 ≤ KB c)
    (hweight : ∀ c ∈ s, ∀ w, List.Sublist w word →
      ‖transitionWeightJet (E i) t.sign t.band c w z‖ ≤
        Kw c * Real.exp (-(c - η) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hchild : ∀ c ∈ s, ∀ u, List.Sublist u word →
      ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
        KB c * Real.exp (η *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖∑ c ∈ s, derivTransition_wordConvolution
        (derivTransition_wordConvolution
          (fun p => complexIndependentJet p (fun y =>
            (c : ℂ) * Complex.exp (-(c : ℂ) *
              Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
            ((A.test i).input z))
          (fun v => trs.remainder i v z))
        (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
        word‖ ≤
      (∑ c ∈ s, (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw c) * max 0 K * KB c) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let f : ℝ → ℂ := fun c =>
    derivTransition_wordConvolution
      (derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) *
            Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
          ((A.test i).input z))
        (fun v => trs.remainder i v z))
      (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
      word
  let bound : ℝ → ℝ := fun c =>
    (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw c) * max 0 K * KB c
  have hterm : ∀ c ∈ s, ‖f c‖ ≤ bound c * Real.exp (-t.budget * S) := by
    intro c hc
    let childJet : List (ComplexDerivativeSlot (n + k)) → ℂ :=
      fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z
    have hcL : childLowerBound T.atlas.tree t.sign t.band t.prefixValues ≤ c :=
      childLowerBound_le _ _ _ _ (hchildren c hc)
    have hweightc : ∀ w, List.Sublist w word →
        ‖transitionWeightJet (E i) t.sign t.band c w z‖ ≤
          Kw c * Real.exp (-(c - η) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      fun w hw => hweight c hc w hw
    have hchildc : ∀ uv ∈ wordSplits word, ‖childJet uv.2‖ ≤
        KB c * Real.exp (η *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      intro uv huv
      simpa [childJet] using hchild c hc uv.2 (wordSplits_sublist word uv huv).2
    have hpaid := deriv_tail_symbol_remainder_one_paid_decay (bandStart := bandStart) T slot σ R Ls t hp H K trs
      c η word hword i z hz hH rate hrate htag U hU hx hUrate hcL hη
      (Kw c) (KB c) (hKw c hc) (hKB c hc) hweightc childJet hchildc
    simpa [f, bound, childJet, S] using hpaid
  simpa [f, bound, S] using deriv_exp_sum_decay s f bound t.budget S hterm

set_option maxHeartbeats 2000000 in
/-- On the retained tail children, the symbol-remainder sum decays at the output budget.
The phase factor is the sum of the weight polynomials over subwords, and the child
prefactor is the larger of the later-child constant and the terminal constant. -/
private theorem deriv_tail_symbol_remainder_retained_decay
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ R.derivatives) (hwordW : word ∈ W.derivatives)
    {i : ι} {z : ℂ}
    (tailCover : DerivCoversAt (L i) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (G Mleaf Bweight : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (_hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
      (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - R.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    (hTerminal : ∀ (sign : Bool) (ν : Space m),
      (sign, PacketLabel.leaf m ν) ∈
        derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R →
      ∀ word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives,
        ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
          (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
          logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ Mleaf)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hH : Hlater.Ready (A.test i).path z.re)
    (hHs : Hs.Ready (A.test i).path z.re)
    (hweight : ∀ (i : ι) (sign : Bool) (j : Fin m) (c : ℝ)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ W.derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).belowSide →
          B.threshold.Ready (A.test i).path z.re →
          (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
            (A.test i).path z.re →
          ‖transitionWeightJet (E i) sign j c word z‖ ≤
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j word c Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(c - 1 / 8) *
                (((A.test i).geometry.determination sign j).scale j z).re))
    (hReady : (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
      (A.test i).path z.re)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hrate : (A.test i).input z ∈ (C.logarithm t.sign t.band t.band).domain rate)
    (htag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hx : (A.test i).input z ∈ U)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate) :
    let D := ((m : ℝ) + 1) * Real.exp 1
    let Kw (c : ℝ) := ∑ u ∈ word.sublists.toFinset,
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c Bweight D
    ‖∑ c ∈ tr.truncation.terms,
        derivTransition_wordConvolution
          (derivTransition_wordConvolution
            (fun p => complexIndependentJet p (fun y =>
              (c : ℂ) * Complex.exp (-(c : ℂ) *
                Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
              ((A.test i).input z))
            (fun v => trs.remainder i v z))
          (fun w => ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet w z)
          word‖ ≤
      (∑ c ∈ tr.truncation.terms,
        (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ * Kw c) * max 0 Ks *
          Real.exp (max G Mleaf)) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  intro D Kw
  classical
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let KB : ℝ → ℝ := fun _ => Real.exp (max G Mleaf)
  have hKw : ∀ c ∈ tr.truncation.terms, 0 ≤ Kw c := by
    intro c _hc
    dsimp [Kw]
    apply Finset.sum_nonneg
    intro u _hu
    exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
  have hKB : ∀ c ∈ tr.truncation.terms, 0 ≤ KB c := fun _ _ => Real.exp_nonneg _
  have hchildren : ∀ c ∈ tr.truncation.terms,
      c ∈ T.atlas.tree.children t.sign t.band t.prefixValues := by
    intro c hc
    exact ((tr.truncation.exact_terms c).mp hc).1
  have hweightPoint : ∀ c ∈ tr.truncation.terms, ∀ w, List.Sublist w word →
      ‖transitionWeightJet (E i) t.sign t.band c w z‖ ≤
        Kw c * Real.exp (-(c - 1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    intro c _hc w hw
    have hwW : w ∈ W.derivatives := W.derivatives_sublist word hwordW w hw
    have hpt := deriv_eighth_weight_on_fringe (c := c) Bweight hweight hz hB hReady w hwW
    have hmem : w ∈ word.sublists.toFinset :=
      List.mem_toFinset.mpr (List.mem_sublists.mpr hw)
    have hfac :
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band w c Bweight D ≤
          ∑ u ∈ word.sublists.toFinset,
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
              Bweight D :=
      Finset.single_le_sum
        (fun u _hu =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
            F t.band u c Bweight D)
        hmem
    calc
      ‖transitionWeightJet (E i) t.sign t.band c w z‖ ≤
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band w c
              Bweight D *
            Real.exp (-(c - 1 / 8) * S) := by
        simpa [S, D] using hpt
      _ ≤ Kw c * Real.exp (-(c - 1 / 8) * S) := by
        have hKwEq : Kw c =
            ∑ u ∈ word.sublists.toFinset,
              Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
                Bweight D := by
          simp [Kw, D]
        rw [hKwEq]
        exact mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
      _ = Kw c * Real.exp (-(c - 1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        simp [S]
  have hchildPoint : ∀ c ∈ tr.truncation.terms, ∀ u, List.Sublist u word →
      ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
        KB c * Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    intro c hc u hu
    have huTail := sub_derivative_tail T slot σ R hword hu
    have hjet := deriv_tail_retained_child_exp (tailCover := tailCover) (bandStart := bandStart) T slot σ R L ht H K tr hc
      G Mleaf Hlater hLater hTerminal hz hB hH huTail
    calc
      ‖((L i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet u z‖ ≤
          Real.exp ((1 / 8) * S + max G Mleaf) := by simpa [S] using hjet
      _ = Real.exp (max G Mleaf) * Real.exp ((1 / 8) * S) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = KB c * Real.exp ((1 / 8) * S) := by simp [KB]
      _ = KB c * Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        simp [S]
  have hη : (1 / 8 : ℝ) + 1 / 8 ≤ 1 := by norm_num
  simpa [S, KB] using
    deriv_tail_symbol_remainder_family_paid_decay (bandStart := bandStart) T slot σ R L Ls t hp Hs Ks trs
      tr.truncation.terms hchildren (1 / 8) hη word hword i z hz hHs
      rate hrate htag U hU hx hUrate Kw KB hKw hKB hweightPoint hchildPoint

/-- The output remainder is five jets. Four are bounded on their own, and the fifth is a
parent band list minus the earlier child bands. -/
private theorem deriv_remainder_pieces_norm
    (jet a b c d e f : ℂ) (Ka Kb Kc Kd Kf decay : ℝ)
    (hjet : jet = a + b + c + d - e + f)
    (ha : ‖a‖ ≤ Ka * decay) (hb : ‖b‖ ≤ Kb * decay)
    (hc : ‖c‖ ≤ Kc * decay) (hd : ‖d‖ ≤ Kd * decay)
    (hf : ‖f - e‖ ≤ Kf * decay) :
    ‖jet‖ ≤ (Ka + Kb + Kc + Kd + Kf) * decay := by
  have hre : jet = a + (b + (c + (d + (f - e)))) := by
    rw [hjet]
    abel_nf
  rw [hre]
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (le_refl _) (norm_add_le _ _)) ?_
  refine le_trans (add_le_add (le_refl _) (add_le_add (le_refl _) (norm_add_le _ _))) ?_
  refine le_trans
    (add_le_add (le_refl _)
      (add_le_add (le_refl _) (add_le_add (le_refl _) (norm_add_le _ _)))) ?_
  refine le_trans (add_le_add ha (add_le_add hb (add_le_add hc (add_le_add hd hf)))) ?_
  exact le_of_eq (by ring)

/-- Above the band `p`, an unreachable label has no slot term, so its derivative raw is the mixed
band sum added to the zero constant. -/
private theorem deriv_unreach_raw_eq
    {sign : Bool} {ℓ : PacketLabel m} (hlev : p.val < ℓ.1.val)
    (hunr : ¬ reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp ℓ.1.isLt) ℓ.2) :
    (derivAtlas T slot σ).raw sign ℓ =
      liftedAdd (liftedConstant Tag (n + k) 0)
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ℓ) := by
  rw [(derivAtlas_spec T slot σ).2.2.2 sign ℓ]
  unfold derivRaw
  rw [if_neg (not_le.mpr hlev)]
  unfold derivSlotTerm
  rw [if_neg hunr]

/-- At or below the band `p`, an unreachable label has derivative raw zero. -/
private theorem deriv_unreach_raw_eq_zero
    {sign : Bool} {ℓ : PacketLabel m} (hlev : ℓ.1.val ≤ p.val)
    (hunr : ¬ reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp ℓ.1.isLt) ℓ.2) :
    (derivAtlas T slot σ).raw sign ℓ = liftedConstant Tag (n + k) 0 := by
  rw [(derivAtlas_spec T slot σ).2.2.2 sign ℓ]
  unfold derivRaw
  rw [if_pos hlev]
  unfold derivSlotTerm
  rw [if_neg hunr]

/-- A representative of a sum with a zero constant summand has the jet of the other summand. -/
private theorem deriv_unreach_add_jet {M : LiftedFunction Tag (n + k)}
    (r : AddRep (liftedConstant Tag (n + k) 0) M)
    (word : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ (liftedAdd (liftedConstant Tag (n + k) 0) M).domain r) :
    complexIndependentJet word ((liftedAdd (liftedConstant Tag (n + k) 0) M).value r) x =
      complexIndependentJet word (M.value r.repG) x := by
  rw [dAddJet_eq r word hx, dConstJet_eq (Tag := Tag) 0 r.repF word x]
  simp

/-- A representative of a lifted constant has jet zero. -/
private theorem deriv_const_rep_jet {g : LiftedFunction Tag (n + k)}
    (hg : g = liftedConstant Tag (n + k) 0) (r : g.Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word (g.value r) x = 0 := by
  subst hg
  rw [dConstJet_eq (Tag := Tag) 0 r word x]
  simp

/-- Transport of `deriv_unreach_add_jet` along an equation of lifted functions. -/
private theorem deriv_unreach_rep_jet
    {g M : LiftedFunction Tag (n + k)} (hg : g = liftedAdd (liftedConstant Tag (n + k) 0) M)
    {lift : Tag} {x : ComplexSpace (n + k)} (r : g.Representative)
    (hx : x ∈ g.domain r) (htag : g.tag r = lift) (word : List (ComplexDerivativeSlot (n + k)))
    (rM : RepresentativeAt M lift x) :
    complexIndependentJet word (g.value r) x =
      complexIndependentJet word (M.value rM.representative) x := by
  subst hg
  have hadd : complexIndependentJet word
      ((liftedAdd (liftedConstant Tag (n + k) 0) M).value r) x =
      complexIndependentJet word (M.value r.repG) x :=
    deriv_unreach_add_jet r word hx
  rw [hadd]
  exact representative_jet_eq M ⟨r.repG, hx.2, r.coherentG.trans htag⟩ rM word

/-- The derivative raw at an unreachable label above the band `p` has the jet of the mixed band
sum, at any representative of that sum with the same lift. -/
private theorem deriv_unreach_jet
    {sign : Bool} {ℓ : PacketLabel m} (hlev : p.val < ℓ.1.val)
    (hunr : ¬ reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp ℓ.1.isLt) ℓ.2)
    {lift : Tag} {x : ComplexSpace (n + k)} (word : List (ComplexDerivativeSlot (n + k)))
    (r : RepresentativeAt ((derivAtlas T slot σ).raw sign ℓ) lift x)
    (rM : RepresentativeAt (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ℓ) lift x) :
    complexIndependentJet word (((derivAtlas T slot σ).raw sign ℓ).value r.representative) x =
      complexIndependentJet word
        ((mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ℓ).value rM.representative) x :=
  deriv_unreach_rep_jet (deriv_unreach_raw_eq T slot σ hlev hunr) r.representative r.contains
    r.same_lift word rM

/-- At an unreachable label at or below the band `p`, the derivative representative has jet
zero. -/
private theorem deriv_unreach_jet_zero
    {sign : Bool} {ℓ : PacketLabel m} (hlev : ℓ.1.val ≤ p.val)
    (hunr : ¬ reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp ℓ.1.isLt) ℓ.2)
    {lift : Tag} {x : ComplexSpace (n + k)} (word : List (ComplexDerivativeSlot (n + k)))
    (r : RepresentativeAt ((derivAtlas T slot σ).raw sign ℓ) lift x) :
    complexIndependentJet word (((derivAtlas T slot σ).raw sign ℓ).value r.representative) x =
      0 := by
  exact deriv_const_rep_jet (deriv_unreach_raw_eq_zero T slot σ hlev hunr) r.representative
    word x

/-- The parent of an output transition at an unreachable prefix: its derivative jet is the mixed
band sum below the output band. -/
private theorem deriv_unreach_parent_value
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hnot : ¬ reachableRawPrefix T.atlas.tree t.sign
      (Nat.le_of_lt t.band.isLt) t.prefixValues) :
    complexIndependentJet word
      (((derivAtlas T slot σ).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value w.parent)
      ((A.test i).input z) =
      ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
        dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
          t.prefixValues q word z).sum := by
  classical
  let label : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  let hr : RepresentativeAt ((derivAtlas T slot σ).raw t.sign label)
      ((E i).lift t.sign t.band) ((A.test i).input z) :=
    ⟨w.parent, w.parent_domain w.input_mem, w.parent_tag⟩
  by_cases hlev : p.val < label.1.val
  · obtain ⟨rMixed, hMixed⟩ := deriv_output_band_list_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ L Ls ht hz
      (dBandsAt (p := p) label) (fun q hq => dMem_bandsAt hq) word
    have hmixedEq : (dBandsAt (p := p) label).foldr
        (fun q acc => liftedAdd (dPiece T slot σ t.sign label q) acc)
        (liftedConstant Tag (n + k) 0) =
        mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign label := by
      dsimp [mixedRaw, dBandsAt, dPiece, label]
    refine (deriv_unreach_jet T slot σ hlev hnot word hr (rMixed.cast hmixedEq)).trans ?_
    exact (dCast_jet hmixedEq rMixed word).trans hMixed
  · have hle : label.1.val ≤ p.val := not_lt.mp hlev
    refine (deriv_unreach_jet_zero T slot σ hle hnot word hr).trans ?_
    rw [dBandsAt_empty (p := p) hle, List.map_nil, List.sum_nil]

/-- Two factors of a self-band pair cannot both lie under their prefixes at an unreachable child
prefix. The right factor is zero below the band, so the initial prefix of the left factor is the
parent prefix, which is unreachable, while the left factor is reachable. -/
private theorem deriv_self_pair_false (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ)
    (hα : ¬ reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α)
    (x y : Space (PacketLabel.child j α c).1.val)
    (hxy : x + y = (PacketLabel.child j α c).2)
    (hx : reachableRawPrefix T.atlas.tree sign
      (Nat.le_of_lt_succ (PacketLabel.child j α c).1.isLt) x)
    (hy : UnderPrefix j 0 ⟨(PacketLabel.child j α c).1, y⟩) : False := by
  obtain ⟨_, hy0⟩ := hy
  apply hα
  have hfun : Fin.init x = α := by
    funext l
    have h1 : x (Fin.castSucc l) + y (Fin.castSucc l) =
        (PacketLabel.child j α c).2 (Fin.castSucc l) :=
      congrFun hxy (Fin.castSucc l)
    have h2 : y (Fin.castSucc l) = 0 := hy0 l
    have h3 : (PacketLabel.child j α c).2 (Fin.castSucc l) = α l := by
      simp [PacketLabel.child, Fin.snoc_castSucc]
    rw [h2, add_zero, h3] at h1
    exact h1
  rw [← hfun]
  exact reachableRawPrefix_init T.atlas.tree sign hx

/-- The self-band term of a child label at an unreachable prefix vanishes. -/
private theorem deriv_self_band_jet_zero
    {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℝ)
    (hα : ¬ reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    dBandJetAt T slot σ L Ls sign (PacketLabel.child j α c).1 (PacketLabel.child j α c).2 j
      word z = 0 := by
  unfold dBandJetAt
  by_cases hq : p ≤ j
  · have hql : j.val < (PacketLabel.child j α c).1.val := Nat.lt_succ_self j.val
    rw [dif_pos hq, dif_pos hql]
    refine Finset.sum_eq_zero fun idx _ => ?_
    unfold dPairLeibnizAt
    split_ifs with hcond
    · exfalso
      obtain ⟨_, hy⟩ := hcond
      have hmem := idx.2
      unfold rawProductFiberFinset at hmem
      rw [Set.Finite.mem_toFinset] at hmem
      obtain ⟨hx, _, hxy⟩ := hmem
      exact deriv_self_pair_false T sign j α c hα idx.1.1 idx.1.2 hxy hx hy
    · rfl
  · rw [dif_neg hq]

/-- A band sum at threshold `c + 1` equals the band sum at threshold `c` when the summand vanishes
on the band `c`. -/
private theorem deriv_filter_succ_sum (f : Fin m → ℂ) (c : ℕ)
    (hf : ∀ q : Fin m, q.val = c → f q = 0) (l : List (Fin m)) :
    ((l.filter fun q => q.val < c + 1).map f).sum =
      ((l.filter fun q => q.val < c).map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hlt : x.val < c
    · have h1 : x.val < c + 1 := by omega
      simp only [List.filter_cons, decide_eq_true_eq, h1, hlt, ↓reduceIte, List.map_cons,
        List.sum_cons, ih]
    · by_cases heq : x.val = c
      · have h1 : x.val < c + 1 := by omega
        simp only [List.filter_cons, decide_eq_true_eq, h1, hlt, ↓reduceIte, List.map_cons,
          List.sum_cons, hf x heq, zero_add, ih]
      · have h2 : ¬ x.val < c + 1 := by omega
        simp only [List.filter_cons, decide_eq_true_eq, h2, hlt, ↓reduceIte, ih]

/-- The output child at an unreachable prefix: its derivative jet is the mixed band sum of the
parent bands, evaluated at the child label. The self band of the child contributes nothing. -/
private theorem deriv_unreach_child_value
    (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (hnot : ¬ reachableRawPrefix T.atlas.tree t.sign
      (Nat.le_of_lt t.band.isLt) t.prefixValues)
    (a : τ.terms) (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
      (((derivAtlas T slot σ).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
      ((A.test i).input z) =
      ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
        dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
          (PacketLabel.child t.band t.prefixValues a.val).1
          (PacketLabel.child t.band t.prefixValues a.val).2 q word z).sum := by
  classical
  have ha : a.val ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget).terms := by
    simpa [hτ] using a.property
  have hlev : p.val < (PacketLabel.child t.band t.prefixValues a.val).1.val := by
    have hpb : p.val ≤ t.band.val := hp
    show p.val < t.band.val + 1
    omega
  have hunr : ¬ reachableRawPrefix T.atlas.tree t.sign
      (Nat.lt_succ_iff.mp (PacketLabel.child t.band t.prefixValues a.val).1.isLt)
      (PacketLabel.child t.band t.prefixValues a.val).2 := by
    intro hreach
    apply hnot
    have hinit := reachableRawPrefix_init T.atlas.tree t.sign hreach
    simpa [PacketLabel.child, Fin.init_snoc] using hinit
  have hlift : dLevelLift (E i) t.sign (PacketLabel.child t.band t.prefixValues a.val).1 =
      deriv_childLift (E i) t.sign t.band := by
    show dLevelLift (E i) t.sign (nextLevel t.band) = deriv_childLift (E i) t.sign t.band
    unfold dLevelLift deriv_childLift
    have hval : ((nextLevel t.band : Fin (m + 1)) : ℕ) = t.band.val + 1 := rfl
    rw [hval]
  have hwTag : ((derivAtlas T slot σ).raw t.sign
      (PacketLabel.child t.band t.prefixValues a.val)).tag (w.child a) =
      deriv_childLift (E i) t.sign t.band :=
    (w.child_data a).2.trans
      ((dTail_raw_lift (L' i) t.sign (PacketLabel.child t.band t.prefixValues a.val).1
        (PacketLabel.child t.band t.prefixValues a.val).2).trans hlift)
  have hqs : ∀ q ∈ dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val),
      p ≤ q ∧ q.val < (PacketLabel.child t.band t.prefixValues a.val).1.val :=
    fun q hq => dMem_bandsAt hq
  obtain ⟨rC, hC⟩ := deriv_output_child_band_list_jet (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls ht hp ha hz
    (dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)) hqs word
  have hmixedEq : (dBandsAt (p := p) (PacketLabel.child t.band t.prefixValues a.val)).foldr
      (fun q acc => liftedAdd
        (dPiece T slot σ t.sign (PacketLabel.child t.band t.prefixValues a.val) q) acc)
      (liftedConstant Tag (n + k) 0) =
      mixedRaw T.atlas (symAtlas T.atlas σ) p π t.sign
        (PacketLabel.child t.band t.prefixValues a.val) := by
    dsimp [mixedRaw, dBandsAt, dPiece]
  have hself : ∀ q : Fin m, q.val = t.band.val →
      dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
        (PacketLabel.child t.band t.prefixValues a.val).1
        (PacketLabel.child t.band t.prefixValues a.val).2 q word z = 0 := by
    intro q hq
    have hqb : q = t.band := Fin.ext hq
    subst hqb
    exact deriv_self_band_jet_zero T slot σ (L i) (fun q h => Ls i q h) t.sign t.band
      t.prefixValues a.val hnot word z
  refine (deriv_unreach_jet T slot σ hlev hunr word
    ⟨w.child a, (w.child_data a).1 w.input_mem, hwTag⟩ (rC.cast hmixedEq)).trans ?_
  refine (dCast_jet hmixedEq rC word).trans (hC.trans ?_)
  unfold dBandsAt
  exact deriv_filter_succ_sum _ t.band.val hself _

/- At an unreachable parent every child prefix is unreachable too, so both
slot terms vanish. In the self-band product a live symbol factor has zero
prefix below that band; a reachable tail factor would then have the forbidden
parent prefix. All self-band terms are therefore zero, leaving only earlier
bands. Read the other factors at the existing local witnesses and use the
finite Leibniz sums. Source: 03-separation.tex:73–76; 04-calculus.tex:387–402. -/
/-- At an unreachable input parent the derivative remainder has only the
parent and child contributions from earlier bands. -/
private theorem deriv_output_remainder_no_self
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L : ∀ i, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (hnot : ¬ reachableRawPrefix T.atlas.tree t.sign
      (Nat.le_of_lt t.band.isLt) t.prefixValues)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
        dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
          t.prefixValues q word z).sum -
      ∑ a : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                (PacketLabel.child t.band t.prefixValues a.val).1
                (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum := by
  classical
  have hp : p ≤ t.band := (hR.2 t ht).1
  rw [deriv_output_remainder_split T slot σ L' τ hz w word,
    deriv_unreach_parent_value (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ L Ls L' τ ht hz w word hnot]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg List.sum (List.map_congr_left fun qp _ => ?_)
  try dsimp only
  rw [deriv_unreach_child_value (tailCover := tailCover) (symbolsCover := symbolsCover) T slot σ R L Ls L' ht hp τ hτ hz w hnot a qp.2]

set_option maxHeartbeats 8000000 in
/-- The output remainder jet decays at the output budget. The constant adds the tail
remainder, the tail-only slots, the symbol remainder, the omitted self-band pairs, and
the parent bands minus the earlier child bands. -/
private theorem deriv_output_remainder_five_decay
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas (E i))
    (Ls : ∀ i (q : Fin m) (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (L' : ∀ i, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E i))
    {t : TransitionRequest m}
    (τ : PrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget)
    (ht : t ∈ R.transitions) (hp : p ≤ t.band)
    (hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget)
    (H : RateThreshold m) (K : ℝ)
    (tr : TailTransitionOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E L
      ⟨t.sign, t.band, t.prefixValues,
        lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
          t.sign t.band 0)⟩ H K)
    {i : ι} {z : ℂ} (tailCover : DerivCoversAt (L i) z)
    (symbolsCover : ∀ q h, DerivCoversAt (Ls i q h) z)
    (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (w : DerivOutputLocalWitness T slot σ (L := L') (t := t) (τ := τ)
      (i := i) (z := z) (hz := hz))
    (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (hxU : (A.test i).input z ∈ U)
    (child : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative)
    (hUchild : ∀ a : tr.truncation.terms,
      U ⊆ (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a))
    (hchildTag : ∀ a : tr.truncation.terms,
      (T.atlas.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
        ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift)
    (rate : (C.logarithm t.sign t.band t.band).Representative)
    (hUrate : U ⊆ (C.logarithm t.sign t.band t.band).domain rate)
    (hrateTag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band)
    (Hs : RateThreshold m) (Ks : ℝ)
    (trs : Blueprint.TailTransitionOn
      (requestedTailRequest t.band
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
      (σ t.band hp).atlas A E (fun a => Ls a t.band hp)
      ⟨t.sign, t.band, 0,
        lowBudget t.budget
          (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩ Hs Ks)
    (hql : t.band.val < (nextLevel t.band).val)
    (hparent : (t.prefixValues, (0 : Space t.band.val)) ∈
      rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
        (Nat.le_of_lt t.band.isLt) t.prefixValues)
    (htail : ∀ c ∈ tr.truncation.terms, c ∈ T.atlas.tree.children t.sign t.band t.prefixValues)
    (hsym : ∀ s ∈ trs.truncation.terms,
      s ∈ (symAtlas T.atlas σ t.band).tree.children t.sign t.band 0)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ R.derivatives) (hwordW : word ∈ W.derivatives)
    (G Mleaf Bweight : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (_hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
      (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - R.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    (hTerminal : ∀ (sign : Bool) (ν : Space m),
      (sign, PacketLabel.leaf m ν) ∈
        derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R →
      ∀ word ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives,
        ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
          (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
          logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ Mleaf)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hHlater : Hlater.Ready (A.test i).path z.re)
    (hHs : Hs.Ready (A.test i).path z.re)
    (hweight : ∀ (i : ι) (sign : Bool) (j : Fin m) (c : ℝ)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ W.derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).belowSide →
          B.threshold.Ready (A.test i).path z.re →
          (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
            (A.test i).path z.re →
          ‖transitionWeightJet (E i) sign j c word z‖ ≤
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F j word c Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(c - 1 / 8) *
                (((A.test i).geometry.determination sign j).scale j z).re))
    (hReady : (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
      (A.test i).path z.re)
    (hH : H.Ready (A.test i).path z.re)
    (GpairTail GpairSym : ℝ)
    (hPairTail : ∀ c ∈ tr.truncation.terms, ∀ u, u.Sublist word →
      ‖((L i).raw t.sign ⟨nextLevel t.band, Fin.snoc t.prefixValues c⟩).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + GpairTail))
    (hPairSym : ∀ s ∈ trs.truncation.terms, ∀ u, u.Sublist word →
      ‖((Ls i t.band hp).raw t.sign
          ⟨nextLevel t.band, Fin.snoc (0 : Space t.band.val) s⟩).jet u z‖ ≤
        Real.exp ((1 / 8) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + GpairSym))
    (Kw : ℝ → ℝ) (hKw : ∀ e, 0 ≤ Kw e)
    (hPairWeight : ∀ e : ℝ, ∀ u ∈ wordSplits word,
      ‖transitionWeightJet (E i) t.sign t.band e u.1 z‖ ≤
        Kw e * Real.exp (-(e - 1 / 4) *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (trAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      TailTransitionOn
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        T.atlas A E L
        ⟨t.sign, t.band, pr.1,
          lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
            t.sign t.band pr.2)⟩ H K)
    (HsAt : ∀ (q : Fin m) (hpq : p ≤ q), RateThreshold m)
    (KsAt : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (trsAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      Blueprint.TailTransitionOn
        (requestedTailRequest q
          (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        (σ q hpq).atlas A E (fun a => Ls a q hpq)
        ⟨t.sign, t.band, pr.2,
          lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
        (HsAt q hpq) (KsAt q hpq))
    (Gtail : ℝ) (Gsym : ∀ (q : Fin m) (hpq : p ≤ q), ℝ)
    (D : ℝ)
    (hChildTail : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ u, List.Sublist u word →
          ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gtail))
    (hChildSym : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ u, List.Sublist u word →
          ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
                Gsym q hpq))
    (hWeight : ∀ c, ∀ u, List.Sublist u word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
          Bweight D *
          Real.exp (-(c - 1 / 8) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hHsAt : ∀ (q : Fin m) (hpq : p ≤ q), (HsAt q hpq).Ready (A.test i).path z.re) :
    let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
    let decay := Real.exp (-t.budget * S)
    let Ka := max 0 K
    let Kb := ∑ c ∈ tr.truncation.terms \ τ.terms,
      (2 : ℝ) ^ word.length *
        ((wordSplits word).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 c
            Bweight (((m : ℝ) + 1) * Real.exp 1)).sum *
        Real.exp (max G Mleaf)
    let Kc := ∑ c ∈ tr.truncation.terms,
      (2 : ℝ) ^ (2 * word.length) * (‖(c : ℂ)‖ *
        (∑ u ∈ word.sublists.toFinset,
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
            Bweight (((m : ℝ) + 1) * Real.exp 1))) * max 0 Ks *
        Real.exp (max G Mleaf)
    let Kd := ∑ c ∈ tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
      if c + s ∉ τ.terms then
        (2 : ℝ) ^ word.length * Kw (c + s) *
          ((2 : ℝ) ^ word.length * ‖(c : ℂ)‖ * Real.exp (GpairTail + GpairSym))
      else 0
    let Kf := ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
      derivParentBandEarlierCoeff T slot σ R L Ls t H K trAt HsAt KsAt trsAt τ word
        Gtail Gsym Bweight D Kw q).sum
    ‖complexIndependentJet word (fun x =>
        ((derivAtlas T slot σ).raw t.sign
          ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
          ∑ a : τ.terms,
            Complex.exp (-(a.val : ℂ) * Complex.exp
              ((C.logarithm t.sign t.band t.band).value w.rate x)) *
              ((derivAtlas T slot σ).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
        ((A.test i).input z)‖ ≤
      (Ka + Kb + Kc + Kd + Kf) * decay := by
  intro S decay Ka Kb Kc Kd Kf
  classical
  let symbolTerm (c : ℝ) : ℂ :=
    derivTransition_wordConvolution
      (derivTransition_wordConvolution
        (fun p => complexIndependentJet p (fun y =>
          (c : ℂ) * Complex.exp (-(c : ℂ) *
            Complex.exp ((C.logarithm t.sign t.band t.band).value rate y)))
          ((A.test i).input z))
        (fun v => trs.remainder i v z))
      (fun ww => ((L i).raw t.sign
        (PacketLabel.child t.band t.prefixValues c)).jet ww z) word
  let jet : ℂ :=
    complexIndependentJet word (fun x =>
      ((derivAtlas T slot σ).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate x)) *
            ((derivAtlas T slot σ).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z)
  let tailRem : ℂ := tr.remainder i (word ++ [slot]) z
  let slotGap : ℂ :=
    ∑ c ∈ tr.truncation.terms \ τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((L i).raw t.sign
            (PacketLabel.child t.band t.prefixValues c)).jet (qp.2 ++ [slot]) z).sum
  let symbolRem : ℂ := ∑ a : tr.truncation.terms, symbolTerm a.val
  let omitted : ℂ :=
    ∑ c ∈ tr.truncation.terms, ∑ s ∈ trs.truncation.terms,
      if c + s ∉ τ.terms then
        derivTransition_wordConvolution
          (fun r => transitionWeightJet (E i) t.sign t.band (c + s) r z)
          (fun v => dPairLeibnizAt T slot σ (sign := t.sign) (L i)
            (fun q h => Ls i q h) hp hql
            (Fin.snoc t.prefixValues c) (Fin.snoc (0 : Space t.band.val) s) v z) word
      else 0
  let earlier : ℂ :=
    ∑ e ∈ τ.terms,
      derivTransition_wordConvolution
        (fun r => transitionWeightJet (E i) t.sign t.band e r z)
        (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
          dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
            (Fin.snoc t.prefixValues e) q v z).sum) word
  let parent : ℂ :=
    ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
      dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign t.band.castSucc
        t.prefixValues q word z).sum
  have hraw := deriv_output_remainder_drop_complement (tailCover := tailCover) (symbolsCover := symbolsCover) (tailReady := hH) (ownReady := hHs) (bandStart := bandStart) T slot σ R hR L Ls L' τ ht hp hτ H K tr
    hz w U hU hxU child hUchild hchildTag rate hUrate hrateTag Hs Ks trs hql hparent htail hsym
    word
  have hjet : jet = tailRem + slotGap + symbolRem + omitted - earlier + parent := by
    exact hraw
  have ha := deriv_tail_parent_slot_remainder_decay (bandStart := bandStart) T slot σ t ht H K tr word hword i z hz hH
  have ha' : ‖tailRem‖ ≤ Ka * decay := by
    dsimp only [tailRem, Ka, decay, S]
    exact ha
  have hb := deriv_tail_only_uniform_slot_sum_decay (tailCover := tailCover) (bandStart := bandStart) T slot σ R L ht τ hτ H K tr word hword
    hwordW hz G Mleaf Bweight Hlater hLater hTerminal hB hHlater hweight hReady
  have hb' : ‖slotGap‖ ≤ Kb * decay := by
    dsimp only [slotGap, Kb, decay, S]
    exact hb
  have hc0 := deriv_tail_symbol_remainder_retained_decay (tailCover := tailCover) (bandStart := bandStart) T slot σ R L Ls ht hp H K tr Hs Ks trs
    word hword hwordW hz G Mleaf Bweight Hlater hLater hTerminal hB hHlater hHs hweight hReady
    rate (hUrate hxU) hrateTag U hU hxU hUrate
  have hcoe : (∑ a : tr.truncation.terms, symbolTerm a.val) =
      (∑ c ∈ tr.truncation.terms, symbolTerm c) := by
    simpa using (Finset.sum_coe_sort (s := tr.truncation.terms) (f := symbolTerm))
  have hcFin : ‖∑ c ∈ tr.truncation.terms, symbolTerm c‖ ≤ Kc * decay := by
    dsimp only [Kc, decay, S]
    simpa [symbolTerm] using hc0
  have hc' : ‖symbolRem‖ ≤ Kc * decay := by
    dsimp only [symbolRem]
    exact hcoe.symm ▸ hcFin
  have hS : 0 ≤ (((A.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hmargin : ∀ c ∈ tr.truncation.terms, ∀ s ∈ trs.truncation.terms,
      c + s ∉ τ.terms → t.budget + 2 * (1 / 4 : ℝ) ≤ c + s := by
    intro c hc s hs hnot
    have hgap := deriv_output_omitted_pair_gap T slot σ R Ls hp τ hτ H K tr Hs Ks trs
      hparent hc hs hnot
    have hhalf : t.budget + 2 * (1 / 4 : ℝ) ≤ max 0 t.budget + 1 := by
      have hbudget : t.budget ≤ max 0 t.budget := le_max_right _ _
      nlinarith
    exact hhalf.trans hgap
  have hd := deriv_omitted_pair_double_sum_decay T slot σ (L i) (fun q h => Ls i q h)
    (sign := t.sign) t.band hp t.prefixValues hql word z tr.truncation.terms
    trs.truncation.terms τ.terms Kw hS hKw hmargin hPairWeight hPairTail hPairSym
  have hd' : ‖omitted‖ ≤ Kd * decay := by
    dsimp only [omitted, Kd, decay, S]
    exact hd
  have hweightBand : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
      (pr : Space t.band.val × Space t.band.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
        t.band.castSucc t.prefixValues)
      (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
      (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
      ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
        ∀ c ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
          ∀ u ∈ wordSplits word,
            ‖transitionWeightJet (E i) t.sign t.band (a + c) u.1 z‖ ≤
              Kw (a + c) * Real.exp (-((a + c) - 1 / 4) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    intro q hpq hqj pr hpr hpref hsym a _ha c _hc u hu
    exact hPairWeight (a + c) u hu
  have hf := deriv_parent_bands_earlier_decay (tailCover := tailCover) (symbolsCover := symbolsCover) (bandStart := bandStart) T slot σ R L Ls t ht H K trAt HsAt KsAt trsAt τ
    hτ word hword i z hz hH hHsAt Gtail Gsym Bweight D Kw hKw hChildTail hChildSym hWeight
    hweightBand
  have hf' : ‖parent - earlier‖ ≤ Kf * decay := by
    dsimp only [parent, earlier, Kf, decay, S]
    exact hf
  have hbound := deriv_remainder_pieces_norm jet tailRem slotGap symbolRem omitted earlier parent
    Ka Kb Kc Kd Kf decay hjet ha' hb' hc' hd' hf'
  simpa [jet] using hbound


/-- A finite family of conditions, each monotone in its bound and each met by some
nonnegative bound, is met by one common nonnegative bound. -/
private theorem deriv_finset_common_bound {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ x M M', M ≤ M' → P x M → P x M')
    (h : ∀ x ∈ s, ∃ M, 0 ≤ M ∧ P x M) : ∃ M, 0 ≤ M ∧ ∀ x ∈ s, P x M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun x hx => by simp at hx⟩
  | insert a s _ ih =>
    obtain ⟨M₁, hM₁, hP₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨M₂, _, hP₂⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨max M₁ M₂, le_max_of_le_left hM₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmono _ _ _ (le_max_left _ _) hP₁
    · exact hmono _ _ _ (le_max_right _ _) (hP₂ x hx)

/-- A retained child of a tail transition is a child of the source truncation at the
transition's budget. -/
private theorem deriv_tail_transition_term_source
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} {u : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn S V A E L u H K) {a : ℝ} (ha : a ∈ tr.truncation.terms) :
    a ∈ (sourcePrefixTruncation V.tree u.sign u.band u.prefixValues u.budget).terms :=
  ((sourcePrefixTruncation V.tree u.sign u.band u.prefixValues u.budget).exact_terms a).mpr
    ⟨((tr.truncation.exact_terms a).mp ha).1, tr.truncation_terms a ha⟩

/-- A retained child of a symbol transition is a child of the source truncation at the
transition's budget. -/
private theorem deriv_symbol_transition_term_source
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} {u : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : Blueprint.TailTransitionOn S V A E L u H K) {a : ℝ} (ha : a ∈ tr.truncation.terms) :
    a ∈ (sourcePrefixTruncation V.tree u.sign u.band u.prefixValues u.budget).terms :=
  ((sourcePrefixTruncation V.tree u.sign u.band u.prefixValues u.budget).exact_terms a).mpr
    ⟨((tr.truncation.exact_terms a).mp ha).1, tr.truncation_terms a ha⟩


private theorem deriv_tail_request_child_coeffKey_mem_of_transition (R : PacketRequest m n k b)
    {u : TransitionRequest m}
    (hu : u ∈ (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).transitions)
    {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T.atlas.tree u.sign u.band u.prefixValues u.budget).terms) :
    (u.sign, PacketLabel.child u.band u.prefixValues a) ∈
      derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R := by
  change u ∈ R.transitions.flatMap (derivTailTransitions T.atlas (symAtlas T.atlas σ) p π) at hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
  exact deriv_tail_request_child_coeffKey_mem T slot σ R ht hu ha

private theorem deriv_symbol_request_child_coeffKey_mem (R : PacketRequest m n k b)
    (q : Fin m) {u : TransitionRequest m}
    (hu : u ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).transitions)
    {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree u.sign u.band u.prefixValues u.budget).terms) :
    (u.sign, PacketLabel.child u.band u.prefixValues a) ∈
      derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R := by
  classical
  change u ∈ R.transitions.flatMap (derivSymbolTransitions T.atlas (symAtlas T.atlas σ) p π q) at hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
  exact Finset.mem_union_right _ (mem_derivativeUseKeys.mpr
    ⟨_, List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨u, hu, deriv_transition_childUse_mem ha⟩⟩, rfl⟩)

/-- A label of a symbol request is a label of the derivative demand. -/
private theorem deriv_symbol_request_label_in_demand
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q)
    {sign : Bool} {α : PacketLabel m}
    (hlabel : (sign, α) ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).labels) :
    (sign, α) ∈ (derivDemand T slot σ R hR).labels := by
  classical
  have hq : q ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩
  have hat : (sign, α) ∈ (symbolDemandAt T slot σ R ⟨q, hq⟩).labels :=
    ((σ q h).demand_refines (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
      ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R)).1
      (Finset.mem_union_left _ hlabel)
  have hfold : ∀ (l : List {q : Fin m // q ∈ bandsFrom p}) (acc : PacketRequest m n k b),
      (⟨q, hq⟩ : {q : Fin m // q ∈ bandsFrom p}) ∈ l →
      (sign, α) ∈ (List.foldr (fun (x : {q : Fin m // q ∈ bandsFrom p})
        (acc : PacketRequest m n k b) => unionReq (symbolDemandAt T slot σ R x) acc)
        acc l).labels := by
    intro l acc hl
    induction l with
    | nil => simp at hl
    | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with hy | hys
      · subst hy
        exact (unionReq_refines_left _ _).1 hat
      · exact (unionReq_refines_right _ _).1 (ih hys)
  have hmem : (⟨q, hq⟩ : {q : Fin m // q ∈ bandsFrom p}) ∈ (bandsFrom p).attach.toList :=
    Finset.mem_toList.mpr (Finset.mem_attach _ _)
  have hsyms : (sign, α) ∈ (symbolDemands T slot σ R).labels := hfold _ _ hmem
  exact (symbolDemands_refines T slot σ R hR).1 hsyms

/-- One constant bounds every terminal label of the symbol request at band `q`, at every
symbol-request word. -/
private theorem deriv_terminal_symbol_bound
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (q : Fin m) (h : p ≤ q)
    (Ls : ∀ i, TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas (E i))
    (hW : (derivLeafDemand T slot σ R hR).Refines W) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (sign : Bool) (ν : Space m),
        (sign, PacketLabel.leaf m ν) ∈
          derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R →
        ∀ word ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).derivatives,
          ∀ i z, z ∈ (Ls i).domain sign (PacketLabel.leaf m ν) →
            (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
            logPlusNorm (((Ls i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let S := derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R
  let keys := derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R
  have hV : (σ q h).atlas ∈ derivLeafAtlases T slot σ := by
    unfold derivLeafAtlases
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨q, List.mem_finRange q, ?_⟩))
    simp [symAtlas, h]
  let P : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)) → ℝ → Prop :=
    fun x M => ∀ ν : Space m, x.1.2 = PacketLabel.leaf m ν →
      ∀ i z, z ∈ (Ls i).domain x.1.1 (PacketLabel.leaf m ν) →
        (∃ j, z ∈ ((A.test i).geometry.room x.1.1 j).domain) →
        logPlusNorm (((Ls i).raw x.1.1 (PacketLabel.leaf m ν)).jet x.2 z) ≤ M
  have hmono : ∀ x M M', M ≤ M' → P x M → P x M' :=
    fun x M M' hMM' hP ν hν i z hz hroom => (hP ν hν i z hz hroom).trans hMM'
  have hP : ∀ x ∈ keys ×ˢ S.derivatives, ∃ M, 0 ≤ M ∧ P x M := by
    intro x hx
    have hxl : (x.1.1, x.1.2) ∈ keys := (Finset.mem_product.mp hx).1
    by_cases hleaf : ∃ ν : Space m, x.1.2 = PacketLabel.leaf m ν
    · obtain ⟨ν₀, hν₀⟩ := hleaf
      rw [hν₀] at hxl
      have hl : (x.1.1, PacketLabel.leaf m ν₀) ∈ derivCutLabels T slot σ R :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩, hxl⟩)
      obtain ⟨M, hM, hbound⟩ :=
        terminal_deriv_leaf_jet_bound T slot σ hR hV hW A E Ls x.1.1 ν₀ hl x.2
      refine ⟨M, hM, fun ν hν i z hz hroom => ?_⟩
      have hνν : PacketLabel.leaf m ν = PacketLabel.leaf m ν₀ := hν.symm.trans hν₀
      rw [hνν] at hz ⊢
      obtain ⟨j, hj⟩ := hroom
      exact hbound i j x.1.1 z hj hz
    · exact ⟨0, le_rfl, fun ν hν => absurd ⟨ν, hν⟩ hleaf⟩
  obtain ⟨M, hM, hall⟩ := deriv_finset_common_bound (keys ×ˢ S.derivatives) P hmono hP
  refine ⟨M, hM, fun sign ν hlabel word hword i z hz hroom => ?_⟩
  exact hall ((sign, PacketLabel.leaf m ν), word) (Finset.mem_product.mpr ⟨hlabel, hword⟩)
    ν rfl i z hz hroom

/-- A requested child grows by at most an eighth plus the larger of the later-child
constant and the terminal constant on the fringe of its parent's band. -/
private theorem deriv_requested_child_exp
    {Labels S W : PacketRequest m n k b} {ι : Type} {V : PacketAtlas Tag F n b}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (L : ∀ i, TailEvalOn S V (E i))
    (G Mleaf : ℝ) (Hlater : RateThreshold m)
    (hLater : ∀ (i : ι) (sign : Bool) (j : Fin m) (_hj : j.val + 1 < m) (α : Space j.val)
      (a : ℝ), (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
      Labels.domainUses →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word ∈ Labels.derivatives →
        ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).fringe →
          (A.test i).workingAnchor - S.backstep < z.re →
          B.threshold.Ready (A.test i).path z.re →
          Hlater.Ready (A.test i).path z.re →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp ((1 / 8) *
              (((A.test i).geometry.determination sign j).scale j z).re + G))
    {keys : Finset (Bool × PacketLabel m)}
    (hTerminal : ∀ (sign : Bool) (ν : Space m),
      (sign, PacketLabel.leaf m ν) ∈ keys →
      ∀ word ∈ Labels.derivatives,
        ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
          (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
          logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ Mleaf)
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {c : ℝ} {z : ℂ}
    (huse : (⟨sign, PacketLabel.child j α c, none, j, .fringe⟩ : PacketDomainUse m) ∈
      Labels.domainUses)
    (hkey : (sign, PacketLabel.child j α c) ∈ keys)
    (hdom : z ∈ (L i).domain sign (PacketLabel.child j α c))
    (bandStart : (A.test i).workingAnchor - S.backstep < z.re)
    (hz : z ∈ ((A.test i).geometry.room sign j).fringe)
    (hB : B.threshold.Ready (A.test i).path z.re)
    (hH : Hlater.Ready (A.test i).path z.re)
    {u : List (ComplexDerivativeSlot (n + k))} (hu : u ∈ Labels.derivatives) :
    ‖((L i).raw sign (PacketLabel.child j α c)).jet u z‖ ≤
      Real.exp ((1 / 8) * (((A.test i).geometry.determination sign j).scale j z).re +
        max G Mleaf) := by
  have hscale : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
    ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  by_cases hlast : j.val + 1 = m
  · let childLabel := PacketLabel.child j α c
    let ν := castLeaf childLabel hlast
    have hleaf : childLabel = PacketLabel.leaf m ν :=
      Hilbert16.PacketCalculus.packetLabel_eq_leaf' childLabel hlast
    have hlabelLeaf : (sign, PacketLabel.leaf m ν) ∈ keys := by
      rw [← hleaf]
      exact hkey
    have hdomLeaf : z ∈ (L i).domain sign (PacketLabel.leaf m ν) := hleaf ▸ hdom
    have hlog := hTerminal sign ν hlabelLeaf u hu i z hdomLeaf ⟨j, hz.1⟩
    have hlog' : logPlusNorm (((L i).raw sign childLabel).jet u z) ≤ Mleaf := by
      rw [hleaf]
      exact hlog
    calc
      ‖((L i).raw sign childLabel).jet u z‖ ≤
          Real.exp (logPlusNorm (((L i).raw sign childLabel).jet u z)) :=
        deriv_norm_le_exp_logPlusNorm _
      _ ≤ Real.exp Mleaf := Real.exp_le_exp.mpr hlog'
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hM : Mleaf ≤ max G Mleaf := le_max_right _ _
        have heighth : (0 : ℝ) ≤ 1 / 8 := by norm_num
        nlinarith [mul_nonneg heighth hscale]
  · have hj : j.val + 1 < m := by omega
    have hjet := hLater i sign j hj α c huse u hu z hz bandStart hB hH
    have hGmax : G ≤ max G Mleaf := le_max_left _ _
    exact hjet.trans (Real.exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 8000000 in
/-- The transitions of a derivative tail, at the source truncation of the derivative tree.
The side weight `need` depends only on the request-level growth of the tail and the symbols;
terminal children are bounded on the ordinary room cut into the coefficient domains of the
tail, the derivative atlas and the symbols. Source: 04-calculus.tex:157–158,280–313,356–402. -/
theorem derivTransitions_with_shape :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → ∀ K, need L K = need L' K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
        (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
        (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a)),
        (∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a)) →
        TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L →
        ∀ TBs : (∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
          (σ q h).atlas A E B (fun a => Ls a q h)),
        (∀ q h t ht, ∀ a ∈ ((TBs q h).transition t ht).truncation.terms, a < max 0 t.budget + 1) →
        ∀ K : ℝ, PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K →
          TailLabelGrowth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A L
            (T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K) →
          (∀ q (h : p ≤ q), TailLabelGrowth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
            (σ q h).atlas A (fun a => Ls a q h) ((σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K)) →
          need R K ≤ R.minimumSideWeight →
          (derivLeafDemand T slot σ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p π R).transitions,
              {τ : TailTransitionOn (tailRequested p π R) (derivAtlas T slot σ) A E L' t H K' //
                τ.truncation = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
                  t.prefixValues t.budget}) := by
  classical
  let DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  let need : PacketRequest m n k b → ℝ → ℝ := fun R K =>
    16 * ((|T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K| +
      ∑ q : Fin m, |symGrowth T slot σ R K q|) + 1)
  refine ⟨need, ?_, ?_, ?_⟩
  · intro R W K
    dsimp [need]
    congr 2
    have hTgrowth : T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot (R.raiseSideWeight W)) K =
        T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K := by
      rw [(DRS.raiseSideWeight R W).1, T.growth_raiseSideWeight]
    have hSgrowth : ∑ q : Fin m, |symGrowth T slot σ (R.raiseSideWeight W) K q| =
        ∑ q : Fin m, |symGrowth T slot σ R K q| := by
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold symGrowth
      split
      · rename_i h
        rw [(DRS.raiseSideWeight R W).2 q, (σ q h).growth_raiseSideWeight]
      · rfl
    rw [hTgrowth, hSgrowth]
  · intro L L' h K
    have hg := derivGrowth_sameShape T slot σ h
    simp only [need, T.growth_sameShape _ _ hg.1 K, hg.2.1 K]
  · intro R hR W ι A E B L Ls L' hEval hTB hTBs hsterms K hleaf ht hs hneed hW
    have hRW : R.Refines W :=
      (tailRequested_refines p π R).trans
        ((derivDemand_refines T slot σ R hR).trans
          ((derivDemand_refines_leaf T slot σ R hR).trans hW))
    have hRside : R.minimumSideWeight ≤ W.minimumSideWeight :=
      hRW.2.2.2.2.1
    let G_tail := |T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K|
    have hmargin_tail : 2 * (G_tail + 1) / (1 / 8 : ℝ) ≤ W.minimumSideWeight := by
      have h1 : 2 * (G_tail + 1) / (1 / 8 : ℝ) ≤ need R K := by
        dsimp [need, G_tail]
        norm_num
        have hpos : 0 ≤ ∑ q : Fin m, |symGrowth T slot σ R K q| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
      exact h1.trans (hneed.trans hRside)
    obtain ⟨H_tail, hH_tail, hchild_tail⟩ :=
      deriv_later_child_norm_bound_of_use (B := B) ht (le_abs_self _) (abs_nonneg _) hmargin_tail (by norm_num)
    have hmargin_sym : ∀ q (h : p ≤ q),
        2 * (|(σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K| + 1) / (1 / 8 : ℝ) ≤
          W.minimumSideWeight := by
      intro q h
      have h1 : 2 * (|(σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K| + 1) / (1 / 8 : ℝ) ≤ need R K := by
        dsimp [need]
        norm_num
        have hterm : |(σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K| ≤
            ∑ q' : Fin m, |symGrowth T slot σ R K q'| := by
          have heq : |(σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K| =
              |symGrowth T slot σ R K q| := by
            unfold symGrowth
            rw [dite_eq_left h]
          rw [heq]
          exact Finset.single_le_sum (f := fun q' => |symGrowth T slot σ R K q'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
        have htail_pos : 0 ≤ |T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K| := abs_nonneg _
        nlinarith
      exact h1.trans (hneed.trans hRside)
    have hband (t : TransitionRequest m) (ht : t ∈ R.transitions) : p ≤ t.band :=
      (hR.2 t ht).1
    have htailParentTransition (t : TransitionRequest m) (ht : t ∈ R.transitions) :
        TailTransitionOn
          (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
          T.atlas A E L
          ⟨t.sign, t.band, t.prefixValues,
            lowBudget t.budget (childLowerBound (symAtlas T.atlas σ t.band).tree
              t.sign t.band 0)⟩ hTB.transitionThreshold hTB.transitionConstant :=
      hTB.transition _ (deriv_tail_parent_transition_mem T slot σ R ht)
    have hsymbolParentTransition (t : TransitionRequest m) (ht : t ∈ R.transitions) :
        Blueprint.TailTransitionOn
          (requestedTailRequest t.band
            (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π t.band R))
          (σ t.band (hband t ht)).atlas A E (fun a => Ls a t.band (hband t ht))
          ⟨t.sign, t.band, 0,
            lowBudget t.budget
              (childLowerBound T.atlas.tree t.sign t.band t.prefixValues)⟩
          (hTBs t.band (hband t ht)).threshold
          (hTBs t.band (hband t ht)).constant :=
      (hTBs t.band (hband t ht)).transition _
        (deriv_symbol_parent_transition_mem T slot σ R ht (hband t ht))
    have hTailFiberTransition (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (q : Fin m) (hq : q ∈ bandsFrom p) (hqj : q < t.band)
        (pr : Space t.band.val × Space t.band.val)
        (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
          t.band.castSucc t.prefixValues)
        (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩) :
        TailTransitionOn
          (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
          T.atlas A E L
          ⟨t.sign, t.band, pr.1,
            lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
              t.sign t.band pr.2)⟩ hTB.transitionThreshold hTB.transitionConstant :=
      hTB.transition _
        (deriv_tail_fiber_transition_mem_of_prefix T slot σ R ht hq hqj pr hpr hpref)
    have hSymbolFiberTransition (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (q : Fin m) (h : p ≤ q) (hqj : q < t.band)
        (pr : Space t.band.val × Space t.band.val)
        (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
          t.band.castSucc t.prefixValues)
        (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩) :
        Blueprint.TailTransitionOn
          (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
          (σ q h).atlas A E (fun a => Ls a q h)
          ⟨t.sign, t.band, pr.2,
            lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
          (hTBs q h).threshold (hTBs q h).constant :=
      (hTBs q h).transition _
        (deriv_symbol_fiber_transition_mem_of_prefix T slot σ R ht hqj pr hpr hsym)
    let symLaterBound (q : Fin m) (h : p ≤ q) :=
      deriv_later_child_norm_bound_of_use (B := B) (hs q h)
        (le_abs_self _) (abs_nonneg _) (hmargin_sym q h) (by norm_num)
    let symGrowthThreshold : RateThreshold m := ⟨(List.finRange m).flatMap fun q =>
      if h : p ≤ q then (symLaterBound q h).choose.comparisons else []⟩
    let symTransitionThreshold : RateThreshold m := ⟨(List.finRange m).flatMap fun q =>
      if h : p ≤ q then (hTBs q h).threshold.comparisons else []⟩
    let H : RateThreshold m := ⟨hTB.threshold.comparisons ++
      H_tail.comparisons ++ symGrowthThreshold.comparisons ++
      hTB.transitionThreshold.comparisons ++ symTransitionThreshold.comparisons ++
      (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).comparisons⟩
    have hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
      intro e he
      simp only [H, List.mem_append] at he
      rcases he with hrest | hweight
      · rcases hrest with hrest | hsymbolTransition
        · rcases hrest with hrest | htailThreshold
          · rcases hrest with hrest | hsymGrowth
            · rcases hrest with hB | htail
              · exact hTB.threshold_expressions e hB
              · exact hH_tail e htail
            · rcases List.mem_flatMap.mp hsymGrowth with ⟨q, hq, hmem⟩
              by_cases h : p ≤ q
              · have hmem' : e ∈ (symLaterBound q h).choose.comparisons := by
                  simpa [symGrowthThreshold, h] using hmem
                exact (symLaterBound q h).choose_spec.1 e hmem'
              · simp [symGrowthThreshold, h] at hmem
          · exact hTB.transitionThreshold_expressions e htailThreshold
        · rcases List.mem_flatMap.mp hsymbolTransition with ⟨q, hq, hmem⟩
          by_cases h : p ≤ q
          · have hmem' : e ∈ (hTBs q h).threshold.comparisons := by
              simpa [symTransitionThreshold, h] using hmem
            exact (hTBs q h).threshold_expressions e hmem'
          · simp [symTransitionThreshold, h] at hmem
      · exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold_expressions
          A (1 / 8) e hweight
    have readyOfH (G : RateThreshold m)
        (hsub : ∀ e ∈ G.comparisons, e ∈ H.comparisons)
        {P : FreePath F} {u : ℝ} (hReady : H.Ready P u) : G.Ready P u := by
      intro e he
      exact hReady e (hsub e he)
    have hTailGrowthMem : ∀ e ∈ H_tail.comparisons, e ∈ H.comparisons := by
      intro e he
      change e ∈ H.comparisons
      simp only [H, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he))))
    have hSymGrowthMem (q : Fin m) (h : p ≤ q) :
        ∀ e ∈ (symLaterBound q h).choose.comparisons, e ∈ H.comparisons := by
      intro e he
      have hmem : e ∈ symGrowthThreshold.comparisons := by
        apply List.mem_flatMap.mpr
        refine ⟨q, List.mem_finRange q, ?_⟩
        simpa only [dite_eq_left h] using he
      change e ∈ H.comparisons
      simp only [H, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
    have hBBoundsMem : ∀ e ∈ hTB.threshold.comparisons,
        e ∈ H.comparisons := by
      intro e he
      change e ∈ H.comparisons
      simp only [H, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he))))
    have hTailTransitionMem : ∀ e ∈ hTB.transitionThreshold.comparisons,
        e ∈ H.comparisons := by
      intro e he
      change e ∈ H.comparisons
      simp only [H, List.mem_append]
      exact Or.inl (Or.inl (Or.inr he))
    have hSymbolTransitionMem (q : Fin m) (h : p ≤ q) :
        ∀ e ∈ (hTBs q h).threshold.comparisons, e ∈ H.comparisons := by
      intro e he
      have hmem : e ∈ symTransitionThreshold.comparisons := by
        apply List.mem_flatMap.mpr
        refine ⟨q, List.mem_finRange q, ?_⟩
        simpa only [dite_eq_left h] using he
      change e ∈ H.comparisons
      simp only [H, List.mem_append]
      exact Or.inl (Or.inr hmem)
    have hWeightTransitionMem : ∀ e ∈
        (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).comparisons,
        e ∈ H.comparisons := by
      intro e he
      change e ∈ H.comparisons
      simp only [H, List.mem_append]
      exact Or.inr he
    have hBBoundsReady : ∀ i z, H.Ready (A.test i).path z →
        B.toUniformPacketBounds.threshold.Ready (A.test i).path z := by
      intro i z hReady
      exact readyOfH _ (fun e he => hBBoundsMem e (hTB.threshold_base e he)) hReady
    have hTailGrowthReady : ∀ i z, H.Ready (A.test i).path z →
        H_tail.Ready (A.test i).path z := by
      intro i z hReady
      exact readyOfH H_tail hTailGrowthMem hReady
    have hSymGrowthReady : ∀ q (h : p ≤ q) i z, H.Ready (A.test i).path z →
        (symLaterBound q h).choose.Ready (A.test i).path z := by
      intro q h i z hReady
      exact readyOfH (symLaterBound q h).choose (hSymGrowthMem q h) hReady
    have hTailTransitionReady : ∀ i z, H.Ready (A.test i).path z →
        hTB.transitionThreshold.Ready (A.test i).path z := by
      intro i z hReady
      exact readyOfH _ hTailTransitionMem hReady
    have hSymbolTransitionReady : ∀ q (h : p ≤ q) i z, H.Ready (A.test i).path z →
        (hTBs q h).threshold.Ready (A.test i).path z := by
      intro q h i z hReady
      exact readyOfH _ (hSymbolTransitionMem q h) hReady
    have hWeightReady : ∀ i z, H.Ready (A.test i).path z →
        (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8)).Ready
          (A.test i).path z := by
      intro i z hReady
      exact readyOfH _ hWeightTransitionMem hReady
    have coverTail (i : ι) (z : ℂ) (hs : (A.test i).workingAnchor - R.backstep ≤ z.re)
        (hr : H.Ready (A.test i).path z.re) : DerivCoversAt (L i) z :=
      fun sign α => hTB.coverage i sign α z ⟨hs, readyOfH _ hBBoundsMem hr⟩
    have coverSymbols (i : ι) (z : ℂ) (hs : (A.test i).workingAnchor - R.backstep ≤ z.re)
        (hr : H.Ready (A.test i).path z.re) (q : Fin m) (hq : p ≤ q) :
        DerivCoversAt (Ls i q hq) z :=
      fun sign α => (hTBs q hq).coverage i sign α z ⟨hs, hSymbolTransitionReady q hq i _ hr⟩
    have hsourceTerms (t : TransitionRequest m) :
        ∀ a ∈ (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
          t.prefixValues t.budget).terms, a < max 0 t.budget + 1 := by
      intro a ha
      exact ((sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
        t.prefixValues t.budget).exact_terms a).mp ha |>.2
    obtain ⟨Mleaf, _hMleaf, hTerminal⟩ := deriv_terminal_tail_bound T slot σ R hR L hW
    obtain ⟨Bweight, _hBweight, hweight⟩ :=
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss B (1 / 8)
        (by norm_num)
    let D : ℝ := ((m : ℝ) + 1) * Real.exp 1
    let Msym : ∀ q : Fin m, p ≤ q → ℝ := fun q h =>
      (deriv_terminal_symbol_bound T slot σ R hR q h (fun i => Ls i q h) hW).choose
    have hMsym (q : Fin m) (h : p ≤ q) :=
      (deriv_terminal_symbol_bound T slot σ R hR q h (fun i => Ls i q h) hW).choose_spec.2
    let Gt : ℝ := max G_tail Mleaf
    let Gsym : ∀ q : Fin m, p ≤ q → ℝ := fun q h =>
      max |(σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K|
        (Msym q h)
    have hC : ∀ t (htR : t ∈ R.transitions) word (hword : word ∈ R.derivatives),
        ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (i : ι) (z : ℂ)
          (bandStart : (A.test i).workingAnchor - R.backstep < z.re)
          (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
          (w : DerivOutputLocalWitness T slot σ (L := L') (t := t)
            (τ := sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
              t.prefixValues t.budget) (i := i) (z := z) (hz := hz)),
          H.Ready (A.test i).path z.re →
          ‖complexIndependentJet word (fun x =>
            ((derivAtlas T slot σ).raw t.sign
              ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
              ∑ a : (sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
                  t.prefixValues t.budget).terms,
                Complex.exp (-(a.val : ℂ) * Complex.exp
                  ((C.logarithm t.sign t.band t.band).value w.rate x)) *
                ((derivAtlas T slot σ).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
            ((A.test i).input z)‖ ≤
            Cst * Real.exp (-t.budget *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      intro t htR word hword
      have hp : p ≤ t.band := (hR.2 t htR).1
      have hwordW : word ∈ W.derivatives := hRW.2.2.1 hword
      set τ := sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
        t.prefixValues t.budget with hτ
      let tr := htailParentTransition t htR
      let trs := hsymbolParentTransition t htR
      let trAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
          (pr : Space t.band.val × Space t.band.val)
          (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
            t.band.castSucc t.prefixValues)
          (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
          (_hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
          TailTransitionOn
            (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
            T.atlas A E L
            ⟨t.sign, t.band, pr.1,
              lowBudget t.budget (childLowerBound (symAtlas T.atlas σ q).tree
                t.sign t.band pr.2)⟩ hTB.transitionThreshold hTB.transitionConstant :=
        fun q hpq hqj pr hpr hpref _ =>
          hTailFiberTransition t htR q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩) hqj
            pr hpr hpref
      let HsAt : ∀ (q : Fin m) (hpq : p ≤ q), RateThreshold m :=
        fun q hpq => (hTBs q hpq).threshold
      let KsAt : ∀ (q : Fin m) (hpq : p ≤ q), ℝ := fun q hpq => (hTBs q hpq).constant
      let trsAt : ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
          (pr : Space t.band.val × Space t.band.val)
          (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
            t.band.castSucc t.prefixValues)
          (_hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
          (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
          Blueprint.TailTransitionOn
            (requestedTailRequest q
              (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
            (σ q hpq).atlas A E (fun a => Ls a q hpq)
            ⟨t.sign, t.band, pr.2,
              lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1)⟩
            (HsAt q hpq) (KsAt q hpq) :=
        fun q hpq hqj pr hpr _ hsym => hSymbolFiberTransition t htR q hpq hqj pr hpr hsym
      let Kw : ℝ → ℝ := fun e => ((wordSplits word).map fun u =>
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u.1 e
          Bweight D).sum
      have hKw : ∀ e, 0 ≤ Kw e := by
        intro e
        apply List.sum_nonneg
        intro x hx
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
      have hWeightAt : ∀ (i : ι) (z : ℂ),
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          H.Ready (A.test i).path z.re →
          ∀ c, ∀ u, List.Sublist u word →
            ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
              Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c
                Bweight D *
                Real.exp (-(c - 1 / 8) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        intro i z hz hReady c u hu
        exact hweight i t.sign t.band c u (W.derivatives_sublist word hwordW u hu) z
          (BandRoom.fringe_subset_belowSide _ hz) (hBBoundsReady i z.re hReady)
          (hWeightReady i z.re hReady)
      have hPairWeightAt : ∀ (i : ι) (z : ℂ),
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          H.Ready (A.test i).path z.re →
          ∀ e : ℝ, ∀ u ∈ wordSplits word,
            ‖transitionWeightJet (E i) t.sign t.band e u.1 z‖ ≤
              Kw e * Real.exp (-(e - 1 / 4) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        intro i z hz hReady e u hu
        have hS : 0 ≤ (((A.test i).geometry.determination t.sign t.band).scale t.band z).re :=
          ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
        have h1 := hWeightAt i z hz hReady e u.1 (wordSplits_sublist word u hu).1
        have hfac : Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
            u.1 e Bweight D ≤ Kw e := by
          apply List.single_le_sum
          · intro x hx
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
            exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
              _ _ _ _ _ _
          · exact List.mem_map.mpr ⟨u, hu, rfl⟩
        have hexp : Real.exp (-(e - 1 / 8) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) ≤
            Real.exp (-(e - 1 / 4) *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact h1.trans (mul_le_mul hfac hexp (Real.exp_nonneg _) (hKw e))
      have hPairTailAt : ∀ (i : ι) (z : ℂ),
          (A.test i).workingAnchor - R.backstep < z.re →
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          H.Ready (A.test i).path z.re →
          ∀ c ∈ tr.truncation.terms, ∀ u, u.Sublist word →
            ‖((L i).raw t.sign ⟨nextLevel t.band, Fin.snoc t.prefixValues c⟩).jet u z‖ ≤
              Real.exp ((1 / 8) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re + Gt) := by
        intro i z bandStart hz hReady c hc u hu
        exact deriv_tail_retained_child_exp (tailCover := (coverTail i z bandStart.le hReady)) (bandStart := bandStart) T slot σ R L htR hTB.transitionThreshold
          hTB.transitionConstant tr hc G_tail Mleaf H_tail hchild_tail hTerminal hz
          (hBBoundsReady i z.re hReady) (hTailGrowthReady i z.re hReady)
          (sub_derivative_tail T slot σ R hword hu)
      have hPairSymAt : ∀ (i : ι) (z : ℂ),
          (A.test i).workingAnchor - R.backstep < z.re →
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          H.Ready (A.test i).path z.re →
          ∀ s ∈ trs.truncation.terms, ∀ u, u.Sublist word →
            ‖((Ls i t.band hp).raw t.sign
                ⟨nextLevel t.band, Fin.snoc (0 : Space t.band.val) s⟩).jet u z‖ ≤
              Real.exp ((1 / 8) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
                  Gsym t.band hp) := by
        intro i z bandStart hz hReady s hs' u hu
        have hmem := deriv_symbol_parent_transition_mem T slot σ R htR hp
        have hsrc0 := deriv_symbol_transition_term_source trs hs'
        have hsymA : symAtlas T.atlas σ t.band = (σ t.band hp).atlas := by simp [symAtlas, hp]
        have hsrc : s ∈ (sourcePrefixTruncation (symAtlas T.atlas σ t.band).tree t.sign t.band 0
            (lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band
              t.prefixValues))).terms := by
          rw [hsymA]
          exact hsrc0
        have hkey := deriv_symbol_request_child_coeffKey_mem T slot σ R t.band hmem hsrc
        have huse := deriv_symbol_request_childUse_mem T slot σ R t.band hmem hsrc
        have hdom := deriv_eval_child_domain (pointCover := (coverSymbols i z bandStart.le hReady t.band hp)) (Ls i t.band hp) t.sign t.band 0 s z huse hz
        exact deriv_requested_child_exp (bandStart := bandStart) (fun i => Ls i t.band hp) _ _ _
          (symLaterBound t.band hp).choose_spec.2 (hMsym t.band hp) huse hkey hdom hz
          (hBBoundsReady i z.re hReady) (hSymGrowthReady t.band hp i z.re hReady)
          (sub_derivative_symbol T slot σ R hword hu)
      have hChildTailAt : ∀ (i : ι) (z : ℂ),
          (A.test i).workingAnchor - R.backstep < z.re →
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          H.Ready (A.test i).path z.re →
          ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
            (pr : Space t.band.val × Space t.band.val)
            (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
              t.band.castSucc t.prefixValues)
            (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
            (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
            ∀ a ∈ (trAt q hpq hqj pr hpr hpref hsym).truncation.terms,
              ∀ u, List.Sublist u word →
                ‖((L i).raw t.sign (PacketLabel.child t.band pr.1 a)).jet u z‖ ≤
                  Real.exp ((1 / 8) *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
                      Gt) := by
        intro i z bandStart hz hReady q hpq hqj pr hpr hpref hsym a ha u hu
        have hq : q ∈ bandsFrom p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩
        have hmem := deriv_tail_fiber_transition_mem_of_prefix T slot σ R htR hq hqj pr hpr hpref
        have hsrc := deriv_tail_transition_term_source (trAt q hpq hqj pr hpr hpref hsym) ha
        have hkey := deriv_tail_request_child_coeffKey_mem_of_transition T slot σ R hmem hsrc
        have huse := deriv_tail_request_childUse_mem T slot σ R hmem hsrc
        have hdom := deriv_eval_child_domain (pointCover := (coverTail i z bandStart.le hReady)) (L i) t.sign t.band pr.1 a z huse hz
        exact deriv_requested_child_exp (bandStart := bandStart) L G_tail Mleaf H_tail hchild_tail hTerminal huse hkey hdom hz
          (hBBoundsReady i z.re hReady) (hTailGrowthReady i z.re hReady)
          (sub_derivative_tail T slot σ R hword hu)
      have hChildSymAt : ∀ (i : ι) (z : ℂ),
          (A.test i).workingAnchor - R.backstep < z.re →
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          H.Ready (A.test i).path z.re →
          ∀ (q : Fin m) (hpq : p ≤ q) (hqj : q < t.band)
            (pr : Space t.band.val × Space t.band.val)
            (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q t.sign
              t.band.castSucc t.prefixValues)
            (hpref : UnderPrefix p π ⟨t.band.castSucc, pr.1⟩)
            (hsym : UnderPrefix q 0 ⟨t.band.castSucc, pr.2⟩),
            ∀ a ∈ (trsAt q hpq hqj pr hpr hpref hsym).truncation.terms,
              ∀ u, List.Sublist u word →
                ‖((Ls i q hpq).raw t.sign (PacketLabel.child t.band pr.2 a)).jet u z‖ ≤
                  Real.exp ((1 / 8) *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
                      Gsym q hpq) := by
        intro i z bandStart hz hReady q hpq hqj pr hpr hpref hsym a ha u hu
        have hmem := deriv_symbol_fiber_transition_mem_of_prefix T slot σ R htR hqj pr hpr hsym
        have hsrc0 := deriv_symbol_transition_term_source (trsAt q hpq hqj pr hpr hpref hsym) ha
        have hsymA : symAtlas T.atlas σ q = (σ q hpq).atlas := by simp [symAtlas, hpq]
        have hsrc : a ∈ (sourcePrefixTruncation (symAtlas T.atlas σ q).tree t.sign t.band pr.2
            (lowBudget t.budget (childLowerBound T.atlas.tree t.sign t.band pr.1))).terms := by
          rw [hsymA]
          exact hsrc0
        have hkey := deriv_symbol_request_child_coeffKey_mem T slot σ R q hmem hsrc
        have huse := deriv_symbol_request_childUse_mem T slot σ R q hmem hsrc
        have hdom := deriv_eval_child_domain (pointCover := (coverSymbols i z bandStart.le hReady q hpq)) (Ls i q hpq) t.sign t.band pr.2 a z huse hz
        exact deriv_requested_child_exp (bandStart := bandStart) (fun i => Ls i q hpq) _ _ _
          (symLaterBound q hpq).choose_spec.2 (hMsym q hpq) huse hkey hdom hz
          (hBBoundsReady i z.re hReady) (hSymGrowthReady q hpq i z.re hReady)
          (sub_derivative_symbol T slot σ R hword hu)
      by_cases hreach : reachableRawPrefix T.atlas.tree t.sign (Nat.le_of_lt t.band.isLt)
          t.prefixValues
      · have hparent : (t.prefixValues, (0 : Space t.band.val)) ∈
            rawPrefixProductFiber T.atlas.tree (symAtlas T.atlas σ t.band).tree t.sign
              (Nat.le_of_lt t.band.isLt) t.prefixValues := by
          refine ⟨hreach, ?_, add_zero _⟩
          intro l
          have hsymA : symAtlas T.atlas σ t.band = (σ t.band hp).atlas := by
            simp [symAtlas, hp]
          rw [hsymA]
          exact (σ t.band hp).zero_reachable t.sign ⟨l.val, _⟩
            (show l.val < t.band.val from l.isLt)
        exact ⟨|_|, abs_nonneg _, fun i z bandStart hz w hReady => by
          obtain ⟨Wtr, _par, child, _rate, hWopen, hxW, _, _, hchild, _, _, _⟩ :=
            tr.local_remainder i z
              ⟨(A.test i).mem_ownerRegion_onTail (L i).room t.sign t.band .fringe bandStart hz,
                bandStart.le, hTailTransitionReady i z.re hReady⟩
          exact le_trans
            (deriv_output_remainder_five_decay (tailCover := (coverTail i z bandStart.le hReady)) (symbolsCover := (coverSymbols i z bandStart.le hReady)) (bandStart := bandStart) T slot σ R hR L Ls L' τ htR hp hτ
              hTB.transitionThreshold hTB.transitionConstant tr hz w (Wtr ∩ w.region)
              (hWopen.inter w.region_open) ⟨hxW, w.input_mem⟩ child
              (fun a => Set.inter_subset_left.trans (hchild a).1) (fun a => (hchild a).2)
              w.rate (Set.inter_subset_right.trans w.rate_domain) w.rate_tag
              (hTBs t.band hp).threshold (hTBs t.band hp).constant trs (Nat.lt_succ_self _)
              hparent
              (deriv_tail_truncation_children T slot σ R hTB.transitionThreshold
                hTB.transitionConstant tr)
              (deriv_symbol_truncation_children T slot σ R Ls hp (hTBs t.band hp).threshold
                (hTBs t.band hp).constant trs)
              word hword hwordW G_tail Mleaf Bweight H_tail hchild_tail hTerminal
              (hBBoundsReady i z.re hReady) (hTailGrowthReady i z.re hReady)
              (hSymbolTransitionReady t.band hp i z.re hReady) hweight
              (hWeightReady i z.re hReady) (hTailTransitionReady i z.re hReady)
              Gt (Gsym t.band hp) (hPairTailAt i z bandStart hz hReady) (hPairSymAt i z bandStart hz hReady)
              Kw hKw (hPairWeightAt i z hz hReady) trAt HsAt KsAt trsAt Gt Gsym D
              (hChildTailAt i z bandStart hz hReady) (hChildSymAt i z bandStart hz hReady)
              (hWeightAt i z hz hReady)
              (fun q hpq => hSymbolTransitionReady q hpq i z.re hReady))
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _))⟩
      · refine ⟨|((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
            derivParentBandEarlierCoeff T slot σ R L Ls t hTB.transitionThreshold
              hTB.transitionConstant trAt HsAt KsAt trsAt τ word Gt Gsym Bweight D Kw q).sum|,
          abs_nonneg _, fun i z bandStart hz w hReady => ?_⟩
        rw [deriv_output_remainder_no_self (tailCover := (coverTail i z bandStart.le hReady)) (symbolsCover := (coverSymbols i z bandStart.le hReady)) T slot σ R hR L Ls L' τ htR hτ hz w hreach word]
        have hf := deriv_parent_bands_earlier_decay (tailCover := (coverTail i z bandStart.le hReady)) (symbolsCover := (coverSymbols i z bandStart.le hReady)) (bandStart := bandStart) T slot σ R L Ls t htR
          hTB.transitionThreshold hTB.transitionConstant trAt HsAt KsAt trsAt τ hτ word hword
          i z hz (hTailTransitionReady i z.re hReady)
          (fun q hpq => hSymbolTransitionReady q hpq i z.re hReady)
          Gt Gsym Bweight D Kw hKw (hChildTailAt i z bandStart hz hReady) (hChildSymAt i z bandStart hz hReady)
          (hWeightAt i z hz hReady)
          (fun q hpq hqj pr hpr hpref hsym a _ c _ u hu =>
            hPairWeightAt i z hz hReady (a + c) u hu)
        have heq : (∑ a : τ.terms, ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
                  dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign
                    (PacketLabel.child t.band t.prefixValues a.val).1
                    (PacketLabel.child t.band t.prefixValues a.val).2 q qp.2 z).sum).sum) =
            ∑ e ∈ τ.terms, derivTransition_wordConvolution
              (fun r => transitionWeightJet (E i) t.sign t.band e r z)
              (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
                dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
                  (Fin.snoc t.prefixValues e) q v z).sum) word :=
          Finset.sum_coe_sort τ.terms (fun e => derivTransition_wordConvolution
            (fun r => transitionWeightJet (E i) t.sign t.band e r z)
            (fun v => ((dBandsAt (p := p) ⟨t.band.castSucc, t.prefixValues⟩).map fun q =>
              dBandJetAt T slot σ (L i) (fun q h => Ls i q h) t.sign (nextLevel t.band)
                (Fin.snoc t.prefixValues e) q v z).sum) word)
        rw [heq]
        exact hf.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _))
    choose Cst hCst0 hCst using hC
    let C' : TransitionRequest m → List (ComplexDerivativeSlot (n + k)) → ℝ := fun t word =>
      if h : t ∈ R.transitions ∧ word ∈ R.derivatives then Cst t h.1 word h.2 else 0
    have hC'0 : ∀ t word, 0 ≤ C' t word := by
      intro t word
      dsimp only [C']
      split_ifs with h
      · exact hCst0 t h.1 word h.2
      · exact le_rfl
    let K' : ℝ := ∑ t ∈ R.transitions.toFinset, ∑ word ∈ R.derivatives, C' t word
    have hC'K : ∀ t ∈ R.transitions, ∀ word ∈ R.derivatives, C' t word ≤ K' := by
      intro t ht word hword
      calc C' t word ≤ ∑ word' ∈ R.derivatives, C' t word' :=
            Finset.single_le_sum (fun w _ => hC'0 t w) hword
        _ ≤ K' := Finset.single_le_sum (f := fun t' => ∑ word' ∈ R.derivatives, C' t' word')
            (fun t' _ => Finset.sum_nonneg fun w _ => hC'0 t' w) (List.mem_toFinset.mpr ht)
    refine ⟨H, hH, K', ⟨fun t htTail => ?_⟩⟩
    have ht : t ∈ R.transitions := by simpa [tailRequested] using htTail
    have hp : p ≤ t.band := (hR.2 t ht).1
    let τ := sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
      t.prefixValues t.budget
    have hτ : τ = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
        t.prefixValues t.budget := rfl
    let localWitness := fun (i : ι) (z : ℂ)
        (hz : z ∈ ((A.test i).onTail (tailRequested p π R) (L' i).room).admittedRegion H t.sign t.band .fringe) =>
      Classical.choice
        (deriv_output_local_witness_nonempty
          (tailCover := coverTail i z hz.2.1 hz.2.2)
          (symbolsCover := coverSymbols i z hz.2.1 hz.2.2)
          T slot σ R L Ls L' ht hp τ hτ
            ((A.test i).ownerRegion_onTail_subset (L' i).room t.sign t.band .fringe hz.1))
    let remainder : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ :=
      fun i word z =>
        if hz : z ∈ ((A.test i).onTail (tailRequested p π R) (L' i).room).admittedRegion H t.sign t.band .fringe then
          let w := localWitness i z hz
          complexIndependentJet word (fun x =>
            ((derivAtlas T slot σ).raw t.sign
              ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
              ∑ a : τ.terms,
                Complex.exp (-(a.val : ℂ) * Complex.exp
                  ((C.logarithm t.sign t.band t.band).value w.rate x)) *
                ((derivAtlas T slot σ).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
            ((A.test i).input z)
        else 0
    refine ⟨{ truncation := τ
              truncation_terms := by
                intro a ha
                exact hsourceTerms t a (by rwa [hτ] at ha)
              remainder := remainder
              local_remainder := by
                intro i z hz
                let w := localWitness i z hz
                refine ⟨w.region, w.parent, w.child, w.rate, w.region_open, w.input_mem,
                  w.parent_domain, w.parent_tag, w.child_data, w.rate_domain, w.rate_tag, ?_⟩
                intro word
                dsimp only [remainder]
                rw [dif_pos hz]
              estimate := by
                intro i word hword z hz
                have hwordR : word ∈ R.derivatives := hword
                have hbound := hCst t ht word hwordR i z
                  (((A.test i).onTail _ (L' i).room).cut_lt_re_of_mem_room hz.1.1)
                  ((A.test i).ownerRegion_onTail_subset (L' i).room t.sign t.band .fringe hz.1)
                  (localWitness i z hz) hz.2.2
                have hC'eq : C' t word = Cst t ht word hwordR := dite_eq_left ⟨ht, hwordR⟩
                have hCK : Cst t ht word hwordR ≤ K' :=
                  hC'eq.symm.le.trans (hC'K t ht word hwordR)
                have hrem : ‖remainder i word z‖ ≤ Cst t ht word hwordR * Real.exp (-t.budget *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                  dsimp only [remainder]
                  rw [dite_eq_left hz]
                  exact hbound
                exact hrem.trans (mul_le_mul_of_nonneg_right hCK (Real.exp_nonneg _)) }, ?_⟩
    exact hτ

/-- Project the source truncations and bounds of the derivative transitions.
Source: 04-calculus.tex:157–158,280–313,356–402. -/
theorem derivTransitions_exists :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
        (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
        (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a)),
        (∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a)) →
        TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L →
        ∀ TBs : (∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
          (σ q h).atlas A E B (fun a => Ls a q h)),
        (∀ q h t ht, ∀ a ∈ ((TBs q h).transition t ht).truncation.terms, a < max 0 t.budget + 1) →
        ∀ K : ℝ, PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K →
          TailLabelGrowth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A L
            (T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K) →
          (∀ q (h : p ≤ q), TailLabelGrowth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
            (σ q h).atlas A (fun a => Ls a q h) ((σ q h).growth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K)) →
          need R K ≤ R.minimumSideWeight →
          (derivLeafDemand T slot σ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p π R).transitions,
              {τ : TailTransitionOn (tailRequested p π R) (derivAtlas T slot σ) A E L' t H K' //
                τ.truncation = sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band
                  t.prefixValues t.budget}) := by
  obtain ⟨need, hr, _, htr⟩ := derivTransitions_with_shape T slot σ
  exact ⟨need, hr, htr⟩

end

end Hilbert16.OwningSymbols
