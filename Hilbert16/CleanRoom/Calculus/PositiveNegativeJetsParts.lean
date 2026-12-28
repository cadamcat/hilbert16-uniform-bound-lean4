import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJets
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The parts of the decay of the derivative chain at the points of a configuration

The premise of the jets of the deleted children (`CoreConfiguration.NegativeChainAt`) splits into the values and the
representatives at the points (`CoreConfiguration.NegativeValuesAt`, named premise) and the growth of
the symbol jets read. On the fringe of a band the growth of the symbol jets has an exponent `K` at the scale of the band
(`CoreConfiguration.FringeSymbolGrowth`, named premise); since the real part of the band scale is at most twice the
angle times the join cost past a level of the configuration (`CoreConfiguration.exists_level_scale`), for angles below
`θ` this is growth at the exponent `2 θ K` at the scale of the join cost
(`CoreConfiguration.expGrowthAt_joinAt_of_scale`). So a configuration with angles below `θ` has its deleted children
decaying along the subwords at every rate `c₀ ≤ A - 2 θ K L` (`CoreConfiguration.childDecayAt_of_parts`): the loss of
the growth is paid by the angle. Source: `04-calculus.tex:494–537`, the factors of logarithmic size
`04-calculus.tex:521–526`, and `Re Z_j ≍ ε_j V_j` on the collar `03-separation.tex:1083–1084`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
  Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

namespace CoreConfiguration

/-- Growth at the exponent `K ≥ 0` at the band scale along points ready at the levels `q` is growth at the exponent
`2 θ K` at the join cost, for angles below `θ`. -/
theorem expGrowthAt_joinAt_of_scale (c : CoreConfiguration D continuation room words) {θ K : ℝ} (hK : 0 ≤ K)
    (angles : c.AnglesBelow θ) (p : ℕ → c.Point)
    (targets : ∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z)
    (joins : ∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) {g : ℕ → ℂ}
    (h : ExpGrowthAt K g (fun q => c.scaleAt (p q))) :
    ExpGrowthAt (2 * θ * K) g (fun q => c.joinAt (p q)) := by
  obtain ⟨q₀, hq₀⟩ := c.exists_level_scale
  obtain ⟨M, hM⟩ := h
  refine ⟨max M 0, (hM.and (eventually_ge_atTop q₀)).mono fun q hq => ?_⟩
  obtain ⟨hq, hqq⟩ := hq
  have hs := hq₀ q hqq (p q) (targets q)
  have he : c.epsAt (p q) ≤ θ := c.epsilon_le_of_anglesBelow angles _ _
  have hV : 0 ≤ c.joinAt (p q) := (Nat.cast_nonneg q).trans (joins q)
  have h1 : c.scaleAt (p q) ≤ 2 * θ * c.joinAt (p q) := by
    nlinarith [mul_le_mul_of_nonneg_right he hV]
  have hKS : K * c.scaleAt (p q) ≤ 2 * θ * K * c.joinAt (p q) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hK]
  calc ‖g q‖ ≤ M * Real.exp (K * c.scaleAt (p q)) := hq
    _ ≤ max M 0 * Real.exp (K * c.scaleAt (p q)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max M 0 * Real.exp (2 * θ * K * c.joinAt (p q)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKS) (le_max_right _ _)

/-- The growth of the symbol jets on the fringe (named premise): along every sequence of points of the configuration
before the last band at one side and band, ready at the levels `q` and with join costs at least `q`, the jets of the
symbols read by the decay at one exponent grow at the exponent `K` at the scale of the band. -/
def FringeSymbolGrowth (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (K : ℝ) :
    Prop :=
  ∀ (p : ℕ → c.Point) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
    (∀ q, (p q).t.sign = sign ∧ (p q).t.band = j) →
    (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
    ∀ w slot (l : Fin m), w.length < OwningSymbols.wordBound c.request' →
      l ∈ mixedBands hm ⟨j.val + 1, by omega⟩ → ∀ α : Space (j.val + 1),
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel (OwningSymbols.wordBound c.request') α →
      reachableRawPrefix (Dc.packet w).tree sign (by omega) α →
      ∀ pr : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
        (prefixFamily (Dc.symbols w slot l) l 0) sign ⟨j.val + 1, by omega⟩ α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ OwningSymbols.wordBound c.request' →
        ExpGrowthAt K (fun i => germJet ((Dc.symbols w slot l).raw sign ⟨⟨j.val + 1, by omega⟩, pr.val.2⟩)
            ((c.O.evaluation (p i).i).lift sign ⟨j.val + 1, hj⟩) ((c.O.family.test (p i).i).input (p i).z) u)
          (fun q => c.scaleAt (p q))

/-- The values and the representatives of the derivative chain at the points of a configuration (named premise):
along every sequence of its points before the last band at one side and band, ready at the levels `q` and with join
costs at least `q`, the derivative raws read have representatives at the lifts and inputs of the members, and their
values at the first-negative labels read decay at the exponent `A` at the scale of the join cost. -/
def NegativeValuesAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (A : ℝ) : Prop :=
  ∀ (p : ℕ → c.Point) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
    (∀ q, (p q).t.sign = sign ∧ (p q).t.band = j) →
    (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
    (∀ w slot (α : Space (j.val + 1)), w.length < OwningSymbols.wordBound c.request' → (α = 0 ∨ FirstNegative α) →
      Dc.ReadLabel (OwningSymbols.wordBound c.request') α →
      reachableRawPrefix (Dc.packet w).tree sign (by omega) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨⟨j.val + 1, by omega⟩, α⟩)
        ((c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩) ((c.O.family.test (p q).i).input (p q).z))) ∧
    (∀ w (α : Space (j.val + 1)), w.length ≤ OwningSymbols.wordBound c.request' →
      reachableRawPrefix (Dc.packet w).tree sign (by omega) α → FirstNegative α →
      Dc.ReadLabel (OwningSymbols.wordBound c.request') α →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨⟨j.val + 1, by omega⟩, α⟩)
          ((c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩) ((c.O.family.test (p q).i).input (p q).z) [])
        (fun q => c.joinAt (p q)))

/-- The values and the representatives of the derivative chain at the points of a configuration (named premise):
along every sequence of its selected points before the last band at one side and band, ready at the levels `q` and with join
costs at least `q`, the derivative raws read have representatives at the lifts and inputs of the members, and their
values at the first-negative labels read decay at the exponent `A` at the scale of the join cost. -/
def NegativeValuesAtOn (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (A : ℝ) (selected : c.Point → Prop) : Prop :=
  ∀ (p : ℕ → c.Point) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
    (∀ q, (p q).t.sign = sign ∧ (p q).t.band = j) →
    (∀ q, selected (p q)) →
    (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
    (∀ w slot (α : Space (j.val + 1)), w.length < OwningSymbols.wordBound c.request' → (α = 0 ∨ FirstNegative α) →
      Dc.ReadLabel (OwningSymbols.wordBound c.request') α →
      reachableRawPrefix (Dc.packet w).tree sign (by omega) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨⟨j.val + 1, by omega⟩, α⟩)
        ((c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩) ((c.O.family.test (p q).i).input (p q).z))) ∧
    (∀ w (α : Space (j.val + 1)), w.length ≤ OwningSymbols.wordBound c.request' →
      reachableRawPrefix (Dc.packet w).tree sign (by omega) α → FirstNegative α →
      Dc.ReadLabel (OwningSymbols.wordBound c.request') α →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨⟨j.val + 1, by omega⟩, α⟩)
          ((c.O.evaluation (p q).i).lift sign ⟨j.val + 1, hj⟩) ((c.O.family.test (p q).i).input (p q).z) [])
        (fun q => c.joinAt (p q)))

/-- The values and the growth on the fringe give the premise of the jets of the deleted children, at the growth exponent
`2 θ K` for angles below `θ`. -/
theorem negativeChainAt_of_parts (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    {A θ K : ℝ} (hK : 0 ≤ K) (angles : c.AnglesBelow θ) (values : c.NegativeValuesAt Dc A)
    (growth : c.FringeSymbolGrowth Dc K) : c.NegativeChainAt Dc A (2 * θ * K) := by
  intro p sign j hj hsb targets joins
  obtain ⟨reps, decay⟩ := values p sign j hj hsb targets joins
  unfold DerivativeChain.DecayAlongAt
  refine ⟨reps, decay, ?_⟩
  intro w slot l hw hl α hα hread hreach pr u hu
  exact c.expGrowthAt_joinAt_of_scale hK angles p targets joins
    (growth p sign j hj hsb targets joins w slot l hw hl α hα hread hreach pr u hu)

/-- A configuration of a packet pruned at its zero prefixes with angles below `θ`, with the values of the derivative
chain decaying at the exponent `A` and the symbol jets growing at the exponent `K ≥ 0` on the fringe, has its deleted
children decaying along the subwords at every rate `c₀ ≤ A - 2 θ K L`, `L` the bound of the lengths of the words. -/
theorem childDecayAt_of_parts (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (pruned : ZeroPrefixPruned C) {A θ K c₀ : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (angles : c.AnglesBelow θ)
    (values : c.NegativeValuesAt Dc A) (growth : c.FringeSymbolGrowth Dc K)
    (hc₀ : c₀ ≤ A - (OwningSymbols.wordBound c.request' : ℝ) * (2 * θ * K)) : c.ChildDecayAt c₀ :=
  c.childDecayAt_of_chainAt Dc pruned (mul_nonneg (mul_nonneg zero_le_two hθ) hK) hc₀
    (c.negativeChainAt_of_parts Dc hK angles values growth)

/-- The selected-point form of deleted-child decay, using the value estimates on those points and
the symbol estimates on the whole fringe. -/
theorem childDecayAtOn_of_parts (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (pruned : ZeroPrefixPruned C) {A θ K c₀ : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (angles : c.AnglesBelow θ)
    {selected : c.Point → Prop} (values : c.NegativeValuesAtOn Dc A selected) (growth : c.FringeSymbolGrowth Dc K)
    (hc₀ : c₀ ≤ A - (OwningSymbols.wordBound c.request' : ℝ) * (2 * θ * K)) : c.ChildDecayAtOn c₀ selected := by
  apply c.childDecayAt_of_chainAt_on Dc pruned (mul_nonneg (mul_nonneg zero_le_two hθ) hK) hc₀
  intro p sign j hj band kept targets joins
  obtain ⟨reps, decay⟩ := values p sign j hj band kept targets joins
  refine ⟨reps, decay, ?_⟩
  intro w slot l hw hl α hα hread hreach pr u hu
  exact c.expGrowthAt_joinAt_of_scale hK angles p targets joins
    (growth p sign j hj band targets joins w slot l hw hl α hα hread hreach pr u hu)

end CoreConfiguration

#print axioms CoreConfiguration.expGrowthAt_joinAt_of_scale
#print axioms CoreConfiguration.FringeSymbolGrowth
#print axioms CoreConfiguration.NegativeValuesAt
#print axioms CoreConfiguration.NegativeValuesAtOn
#print axioms CoreConfiguration.negativeChainAt_of_parts
#print axioms CoreConfiguration.childDecayAt_of_parts
#print axioms CoreConfiguration.childDecayAtOn_of_parts

end Hilbert16.CleanRoom
