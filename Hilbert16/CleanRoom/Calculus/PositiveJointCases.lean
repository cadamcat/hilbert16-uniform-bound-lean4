import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveInsideWindow
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointSmall
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The placed leaves in the two cases along one subsequence

Along a subsequence of inside points of band `j` read through certified tests, terminal families at the leaves of a
first set (band `j`) and of a second set (band `j - 1`) are anchored at tails of the points and read through the tests.
With one tail `M` past all of them and past the small errors and side cosines, and a further subsequence `ψ₃`, every
family is reindexed to the points `z (ψ₁ (ψ₃ q + M))`. Case A, the points above the good contour plus collar of band
`j - 1` of every next test of the first set: the zero leaf and the prefixed leaves of band `j` are placed
(`CoreConfiguration.placedA_of_joint`). Case B, the points at or below it for some leaf of the first set at every
member: the points lie in the member's fringe of band `j - 1`, and the zero leaf and the prefixed leaves of band
`j - 1` of the second set, with a quarter of the first angles there, are placed (`CoreConfiguration.placedB_of_joint`).
Source: `03-separation.tex:106–112,244–251,1128–1147,1335–1374,1409–1427`; `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- A leaf family anchored at a tail `N` of the points, reindexed to the points `z (ψ₁ (ψ₃ q + M))` for a later tail `M`:
the clauses of a leaf at its members become clauses at the reindexed points. -/
theorem shifted_leafUsing {mode : TerminalStripMode} {C' : PacketCore Tag F n b} {D' : PacketData C'} {p : Fin m} {ell : Space m} {e : ℝ}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily D'.pathSupply p ell e last) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (lift : ℕ → Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (Z : ℕ → ℂ) {N M : ℕ}
    (hNM : N ≤ M) (per : ∀ q, T.anchor q = (Z (q + N)).re ∧
      LeafAt (T.isolated q) (Tt (q + N)) (lift (q + N)) sign j (Z (q + N)))
    {ψ₃ : ℕ → ℕ} (hψ₃ : StrictMono ψ₃) :
    ∃ T' : ControlledTerminalFamily D'.pathSupply p ell e last, T'.epsilon = T.epsilon ∧
      (mode.carried T → mode.carried T') ∧ ∀ q,
      (Z (ψ₃ q + M)).re = T'.anchor q ∧
      LeafAt (T'.isolated q) (Tt (ψ₃ q + M)) (lift (ψ₃ q + M)) sign j (Z (ψ₃ q + M)) := by
  refine ⟨ControlledTerminalFamily.reindex T (fun q => ψ₃ q + (M - N))
    (tendsto_atTop_mono (fun q => Nat.le_add_right _ _) hψ₃.tendsto_atTop), rfl, fun h => TerminalStripMode.carried_reindex h _, fun q => ?_⟩
  have e' : ψ₃ q + (M - N) + N = ψ₃ q + M := by omega
  obtain ⟨anch, leaf⟩ := per (ψ₃ q + (M - N))
  rw [e'] at anch leaf
  exact ⟨anch.symm, leaf⟩


theorem shifted_leaf {C' : PacketCore Tag F n b} {D' : PacketData C'} {p : Fin m} {ell : Space m} {e : ℝ}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily D'.pathSupply p ell e last) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (lift : ℕ → Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (Z : ℕ → ℂ) {N M : ℕ}
    (hNM : N ≤ M) (per : ∀ q, T.anchor q = (Z (q + N)).re ∧
      LeafAt (T.isolated q) (Tt (q + N)) (lift (q + N)) sign j (Z (q + N)))
    {ψ₃ : ℕ → ℕ} (hψ₃ : StrictMono ψ₃) :
    ∃ T' : ControlledTerminalFamily D'.pathSupply p ell e last, T'.epsilon = T.epsilon ∧
      (SlowCarried T → SlowCarried T') ∧ ∀ q,
      (Z (ψ₃ q + M)).re = T'.anchor q ∧
      LeafAt (T'.isolated q) (Tt (ψ₃ q + M)) (lift (ψ₃ q + M)) sign j (Z (ψ₃ q + M)) :=
  shifted_leafUsing (mode := .slow) T Tt lift sign j Z hNM per hψ₃

/-- Carry the strip of the certified tests into a terminal leaf along the same paths. -/
theorem carried_of_leaf {mode : TerminalStripMode} {C' : PacketCore Tag F n b} {D' : PacketData C'}
    {p : Fin m} {ell : Space m} {e : ℝ} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily D'.pathSupply p ell e last) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (lift : ℕ → Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (Z : ℕ → ℂ) {N : ℕ}
    (per : ∀ q, T.anchor q = (Z (q + N)).re ∧
      LeafAt (T.isolated q) (Tt (q + N)) (lift (q + N)) sign j (Z (q + N)))
    (strip : mode.tests Tt) {Lc : ℝ} (back : T.backstep ≤ Lc) (recede : ∀ q, mode.stripStart (Tt q) + Lc ≤ (Z q).re) :
    mode.carried T :=
  TerminalStripMode.carried_of_same strip N (fun q => (per q).2.1) fun q => by
    rw [(per q).1]
    exact (add_le_add_right back _).trans (recede (q + N))

/-- A terminal family whose isolations are leaves read through slow tests at points at least `Lc` past their working
anchors, with backstep at most `Lc`, is carried by those tests. -/
theorem slowCarried_of_leaf {C' : PacketCore Tag F n b} {D' : PacketData C'} {p : Fin m} {ell : Space m} {e : ℝ}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily D'.pathSupply p ell e last) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (lift : ℕ → Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (Z : ℕ → ℂ) {N : ℕ}
    (per : ∀ q, T.anchor q = (Z (q + N)).re ∧
      LeafAt (T.isolated q) (Tt (q + N)) (lift (q + N)) sign j (Z (q + N)))
    (slow : SlowTests Tt) {Lc : ℝ} (back : T.backstep ≤ Lc) (recede : ∀ q, (Tt q).workingAnchor + Lc ≤ (Z q).re) :
    SlowCarried T := by
  refine ⟨R₁, fun q => Tt (q + N), slow.comp (tendsto_add_atTop_nat N), fun q => (per q).2.1, fun q => ?_⟩
  show (Tt (q + N)).workingAnchor + T.backstep ≤ T.anchor q
  rw [(per q).1]
  linarith [recede (q + N)]

/-- The clauses of the source at a point turn into the clauses at any equal prefix. -/
theorem SourcePointClauses.of_eq {R : PacketRequest m n k b} {O : PacketTest F n b R} {EO : PacketEvaluation C O}
    {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}
    {I : TerminalIsolation G a last e} {sign : Bool} {j : Fin m} {z : ℂ} {μ μ' : Space j.val} (h : μ = μ')
    (hc : SourcePointClauses O EO I sign j z μ) : SourcePointClauses O EO I sign j z μ' := by
  subst h
  exact hc

theorem lastBand_ge (h : 0 < m) (j : Fin m) : j ≤ lastBand h := Fin.le_def.mpr (by simp only [lastBand]; omega)

/-- A special leaf `x₀` placed at band `b` along a sequence: a terminal family at the leaf anchored at the points, with
the clauses of the source at the prefix of the leaf and the points placed. -/
def LeafPlacedAtUsing (mode : TerminalStripMode) (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) :
    Prop :=
  ∃ T' : ControlledTerminalFamily (Dc.data x₀.1).pathSupply (lastBand hm) x₀.2.1 x₀.2.2 (Nat.sub_add_cancel hm),
    mode.carried T' ∧ ∀ q, (z q).re = T'.anchor q ∧
      SourcePointClauses (c.O.family.test (i q)) (c.O.evaluation (i q)) (T'.isolated q) sign b (z q)
        (prefixCoefficients x₀.2.1 b) ∧
      TerminalPlace (T'.isolated q) sign b (z q)

def LeafPlacedAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) :
    Prop :=
  ∃ T' : ControlledTerminalFamily (Dc.data x₀.1).pathSupply (lastBand hm) x₀.2.1 x₀.2.2 (Nat.sub_add_cancel hm),
    SlowCarried T' ∧ ∀ q, (z q).re = T'.anchor q ∧
      SourcePointClauses (c.O.family.test (i q)) (c.O.evaluation (i q)) (T'.isolated q) sign b (z q)
        (prefixCoefficients x₀.2.1 b) ∧
      TerminalPlace (T'.isolated q) sign b (z q)

/-- The zero leaf of a word placed is `ZeroLeafPlaced`. -/
theorem LeafPlacedAtUsing.zero {mode : TerminalStripMode} {c : CoreConfiguration D continuation room words} {Dc : DerivativeChain C hm}
    {word : List (ComplexDerivativeSlot (n + k))} {sign : Bool} {b : Fin m} {i : ℕ → c.ι} {z : ℕ → ℂ}
    (h : LeafPlacedAtUsing mode c Dc (word, 0, 0) sign b i z) : ZeroLeafPlaced c Dc word sign b i z := by
  obtain ⟨T', -, hT'⟩ := h
  exact ⟨lastBand hm, Nat.sub_add_cancel hm, T', lastBand_ge hm b, fun q => ⟨(hT' q).1,
    SourcePointClauses.of_eq (by funext l; rfl) (hT' q).2.1, (hT' q).2.2⟩⟩


theorem LeafPlacedAt.zero {c : CoreConfiguration D continuation room words} {Dc : DerivativeChain C hm}
    {word : List (ComplexDerivativeSlot (n + k))} {sign : Bool} {b : Fin m} {i : ℕ → c.ι} {z : ℕ → ℂ}
    (h : LeafPlacedAt c Dc (word, 0, 0) sign b i z) : ZeroLeafPlaced c Dc word sign b i z :=
  LeafPlacedAtUsing.zero (mode := .slow) h

/-- The leaf of a free index with exponent `a` at its node: the vector `a` at the node, with last exponent `a` at the
last band and `0` below it. -/
def freeLeafAt (h : 0 < m) (node : Fin m) (a : ℝ) : Space m × ℝ :=
  (Pi.single node a, if node < lastBand h then 0 else a)

/-- The leaf of a free index with exponent `a` at a node from the band on, placed, is `FreeLeafPlaced`. -/
theorem LeafPlacedAtUsing.freeAt {mode : TerminalStripMode} {c : CoreConfiguration D continuation room words} {Dc : DerivativeChain C hm}
    {word : List (ComplexDerivativeSlot (n + k))} {node : Fin m} {a : ℝ} {sign : Bool} {b : Fin m} (hbn : b ≤ node)
    {i : ℕ → c.ι} {z : ℕ → ℂ}
    (h : LeafPlacedAtUsing mode c Dc (word, (freeLeafAt hm node a).1, (freeLeafAt hm node a).2) sign b i z) :
    FreeLeafPlaced c Dc word node a sign b i z := by
  obtain ⟨T', -, hT'⟩ := h
  have hpre : prefixCoefficients (freeLeafAt hm node a).1 b = 0 := by
    funext l
    have hne : (⟨l.val, lt_trans l.isLt b.isLt⟩ : Fin m) ≠ node := fun h => by
      have := congrArg Fin.val h
      have := Fin.le_def.mp hbn
      simp only at *
      omega
    simp [freeLeafAt, prefixCoefficients, Pi.single_apply, hne]
  have shape : (node < lastBand hm ∧ (freeLeafAt hm node a).1 = Pi.single node a ∧ (freeLeafAt hm node a).2 = 0) ∨
      (node = lastBand hm ∧ (∀ i : Fin m, i < lastBand hm → (freeLeafAt hm node a).1 i = 0) ∧
        (freeLeafAt hm node a).2 = a) := by
    by_cases hn : node < lastBand hm
    · exact Or.inl ⟨hn, rfl, by simp [freeLeafAt, hn]⟩
    · have he : node = lastBand hm := le_antisymm (lastBand_ge hm node) (not_lt.mp hn)
      refine Or.inr ⟨he, fun i hi => ?_, by simp [freeLeafAt, hn]⟩
      have hne : i ≠ node := by
        rw [he]
        exact ne_of_lt hi
      simp [freeLeafAt, Pi.single_apply, hne]
  exact ⟨lastBand hm, Nat.sub_add_cancel hm, _, _, T', shape, fun q => ⟨(hT' q).1,
    SourcePointClauses.of_eq hpre (hT' q).2.1, (hT' q).2.2⟩⟩


theorem LeafPlacedAt.freeAt {c : CoreConfiguration D continuation room words} {Dc : DerivativeChain C hm}
    {word : List (ComplexDerivativeSlot (n + k))} {node : Fin m} {a : ℝ} {sign : Bool} {b : Fin m} (hbn : b ≤ node)
    {i : ℕ → c.ι} {z : ℕ → ℂ}
    (h : LeafPlacedAt c Dc (word, (freeLeafAt hm node a).1, (freeLeafAt hm node a).2) sign b i z) :
    FreeLeafPlaced c Dc word node a sign b i z :=
  LeafPlacedAtUsing.freeAt (mode := .slow) hbn h

/-- Case A along one subsequence: when the points lie above the good contour plus collar of band `j - 1` of every next
test of the leaves of band `j`, the special leaf and the prefixed leaves of band `j` are placed along the
reindexed points. -/
theorem CoreConfiguration.placedA_of_jointUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {sign : Bool} {j : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q)) {ψ₁ : ℕ → ℕ}
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (ET : ∀ q, PacketEvaluation C₁ (Tt q))
    (certT : ∀ q, CertifiedPointAt (c.A.test (i (ψ₁ q))) (c.seed (i (ψ₁ q))).lift (Tt q) (ET q) sign j (z (ψ₁ q)))
    (strip : mode.tests Tt) {Lc : ℝ} (recedeT : ∀ q, mode.stripStart (Tt q) + Lc ≤ (z (ψ₁ q)).re)
    {L : ℕ} {x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} {S : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)} {r : Fin m} {a : ℝ}
    (hS : bandLeaves Dc L x₀ sign j r a ⊆ S)
    (N₁ : ∀ x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ, x ∈ S → ℕ)
    (T₁ : ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm))
    (per₁ : ∀ x hx q, (T₁ x hx).anchor q = (z (ψ₁ (q + N₁ x hx))).re ∧
      LeafAt ((T₁ x hx).isolated q) (Tt (q + N₁ x hx)) (c.seed (i (ψ₁ (q + N₁ x hx)))).lift sign j
        (z (ψ₁ (q + N₁ x hx))))
    (back₁ : ∀ x hx, (T₁ x hx).backstep ≤ Lc)
    (angle₁ : ∀ x hx, 2 * (T₁ x hx).epsilon j ≤ (c.A.test (i 0)).geometry.epsilon j)
    (hεA : ∀ i' : c.ι, (c.A.test i').geometry.epsilon j = (c.A.test (i 0)).geometry.epsilon j)
    {M : ℕ} (hM : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx, N₁ x hx ≤ M) {ψ₃ : ℕ → ℕ} (hψ₃ : StrictMono ψ₃)
    (err : ∀ q, M ≤ q → (c.A.test (i (ψ₁ q))).geometry.error.value (z (ψ₁ q)).re ≤ 1 / 10 ∧
      (c.O.family.test (i (ψ₁ q))).geometry.error.value (z (ψ₁ q)).re ≤ 1 / 10)
    (above : ∀ q (hj0 : 0 < j.val), ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx,
      (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).good
          (z (ψ₁ (ψ₃ q + M))).re +
        (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth
          (z (ψ₁ (ψ₃ q + M))).re < signedHeight sign (z (ψ₁ (ψ₃ q + M)))) :
    LeafPlacedAtUsing mode c Dc x₀ sign j (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) ∧
      PrefixLeavesPlaced c Dc L a sign j r (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) := by
  have hjp := lastBand_ge hm j
  have key : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx : x ∈ S,
      ∃ T' : ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm),
        mode.carried T' ∧ ∀ q, (z (ψ₁ (ψ₃ q + M))).re = T'.anchor q ∧
          SourcePointClauses (c.O.family.test (i (ψ₁ (ψ₃ q + M)))) (c.O.evaluation (i (ψ₁ (ψ₃ q + M))))
            (T'.isolated q) sign j (z (ψ₁ (ψ₃ q + M))) (prefixCoefficients x.2.1 j) ∧
          TerminalPlace (T'.isolated q) sign j (z (ψ₁ (ψ₃ q + M))) := by
    intro x hxs hx
    have hNM := hM x hxs hx
    refine ⟨ControlledTerminalFamily.reindex (T₁ x hx) (fun q => ψ₃ q + (M - N₁ x hx))
      (tendsto_atTop_mono (fun q => Nat.le_add_right _ _) hψ₃.tendsto_atTop),
      (TerminalStripMode.carried_reindex (carried_of_leaf (mode := mode) (T₁ x hx) Tt (fun q => (c.seed (i (ψ₁ q))).lift) sign j (fun q => z (ψ₁ q))
        (per₁ x hx) strip (back₁ x hx) recedeT) _), fun q => ?_⟩
    have e' : ψ₃ q + (M - N₁ x hx) + N₁ x hx = ψ₃ q + M := by omega
    obtain ⟨anch, leaf⟩ := per₁ x hx (ψ₃ q + (M - N₁ x hx))
    rw [e'] at anch leaf
    have errs := err (ψ₃ q + M) (Nat.le_add_left _ _)
    refine ⟨anch.symm, c.placed_of_above Dc (inside _) errs.1 errs.2 hC₁ (certT _)
      ((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))) hjp leaf ?_ (fun hj0 => above q hj0 x hxs hx)⟩
    rw [(T₁ x hx).epsilon_fixed, hεA]
    exact angle₁ x hx
  refine ⟨key x₀ (Or.inl rfl) (hS (Or.inl rfl)), ?_⟩
  intro w α hw hreach hfn hnp
  have hxs : (w, (readLeaf hm j α r a).1, (readLeaf hm j α r a).2) ∈ bandLeaves Dc L x₀ sign j r a :=
    Or.inr ⟨w, α, hw, hreach, hfn, hnp, rfl⟩
  obtain ⟨T', -, hT'⟩ := key _ hxs (hS hxs)
  exact ⟨lastBand hm, Nat.sub_add_cancel hm, _, _, T', hjp, readLeaf_prefix hm j α r a,
    readLeaf_shape hm j α a, fun q => ⟨(hT' q).1,
      SourcePointClauses.of_eq (readLeaf_prefix hm j α r a) (hT' q).2.1, (hT' q).2.2⟩⟩


theorem CoreConfiguration.placedA_of_joint (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {sign : Bool} {j : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q)) {ψ₁ : ℕ → ℕ}
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (ET : ∀ q, PacketEvaluation C₁ (Tt q))
    (certT : ∀ q, CertifiedPointAt (c.A.test (i (ψ₁ q))) (c.seed (i (ψ₁ q))).lift (Tt q) (ET q) sign j (z (ψ₁ q)))
    (slowT : SlowTests Tt) {Lc : ℝ} (recedeT : ∀ q, (Tt q).workingAnchor + Lc ≤ (z (ψ₁ q)).re)
    {L : ℕ} {x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} {S : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)} {r : Fin m} {a : ℝ}
    (hS : bandLeaves Dc L x₀ sign j r a ⊆ S)
    (N₁ : ∀ x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ, x ∈ S → ℕ)
    (T₁ : ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm))
    (per₁ : ∀ x hx q, (T₁ x hx).anchor q = (z (ψ₁ (q + N₁ x hx))).re ∧
      LeafAt ((T₁ x hx).isolated q) (Tt (q + N₁ x hx)) (c.seed (i (ψ₁ (q + N₁ x hx)))).lift sign j
        (z (ψ₁ (q + N₁ x hx))))
    (back₁ : ∀ x hx, (T₁ x hx).backstep ≤ Lc)
    (angle₁ : ∀ x hx, 2 * (T₁ x hx).epsilon j ≤ (c.A.test (i 0)).geometry.epsilon j)
    (hεA : ∀ i' : c.ι, (c.A.test i').geometry.epsilon j = (c.A.test (i 0)).geometry.epsilon j)
    {M : ℕ} (hM : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx, N₁ x hx ≤ M) {ψ₃ : ℕ → ℕ} (hψ₃ : StrictMono ψ₃)
    (err : ∀ q, M ≤ q → (c.A.test (i (ψ₁ q))).geometry.error.value (z (ψ₁ q)).re ≤ 1 / 10 ∧
      (c.O.family.test (i (ψ₁ q))).geometry.error.value (z (ψ₁ q)).re ≤ 1 / 10)
    (above : ∀ q (hj0 : 0 < j.val), ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx,
      (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).good
          (z (ψ₁ (ψ₃ q + M))).re +
        (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth
          (z (ψ₁ (ψ₃ q + M))).re < signedHeight sign (z (ψ₁ (ψ₃ q + M)))) :
    LeafPlacedAt c Dc x₀ sign j (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) ∧
      PrefixLeavesPlaced c Dc L a sign j r (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) :=
  c.placedA_of_jointUsing (mode := .slow) Dc i z inside hC₁ Tt ET certT slowT recedeT hS N₁ T₁ per₁ back₁
    angle₁ hεA hM hψ₃ err above

/-- Case B along one subsequence: when at every member the points lie at or below the good contour plus collar of band
`i = j - 1` of the next test of some leaf of band `j`, they lie in the member's fringe of band `i`, and the zero leaf of
the special leaf and the prefixed leaves of band `i` of a second set with a quarter of the first angles at band `i` are placed
along the reindexed points, when the errors and the side cosines are small past the tail. -/
theorem CoreConfiguration.placedB_of_jointUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val)
    (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q)) {ψ₁ : ℕ → ℕ}
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (ET : ∀ q, PacketEvaluation C₁ (Tt q))
    (certT : ∀ q, CertifiedPointAt (c.A.test (i (ψ₁ q))) (c.seed (i (ψ₁ q))).lift (Tt q) (ET q) sign j (z (ψ₁ q)))
    (strip : mode.tests Tt) {Lc : ℝ} (recedeT : ∀ q, mode.stripStart (Tt q) + Lc ≤ (z (ψ₁ q)).re)
    {L : ℕ} {x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} {S : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)} {r r' : Fin m}
    {a a' : ℝ} (hS : bandLeaves Dc L x₀ sign bnd r' a' ⊆ S)
    (N₁ : ∀ x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ, x ∈ S → ℕ)
    (T₁ : ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm))
    (per₁ : ∀ x hx q, (T₁ x hx).anchor q = (z (ψ₁ (q + N₁ x hx))).re ∧
      LeafAt ((T₁ x hx).isolated q) (Tt (q + N₁ x hx)) (c.seed (i (ψ₁ (q + N₁ x hx)))).lift sign j
        (z (ψ₁ (q + N₁ x hx))))
    (N₂ : ∀ x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ, x ∈ S → ℕ)
    (T₂ : ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm))
    (per₂ : ∀ x hx q, (T₂ x hx).anchor q = (z (ψ₁ (q + N₂ x hx))).re ∧
      LeafAt ((T₂ x hx).isolated q) (Tt (q + N₂ x hx)) (c.seed (i (ψ₁ (q + N₂ x hx)))).lift sign j
        (z (ψ₁ (q + N₂ x hx))))
    (back₂ : ∀ x hx, (T₂ x hx).backstep ≤ Lc)
    (angleQ : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx, ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy,
      4 * (T₂ y hy).epsilon bnd ≤ (T₁ x hx).epsilon bnd)
    (angleB : ∀ y hy, 2 * (T₂ y hy).epsilon bnd ≤ (c.A.test (i 0)).geometry.epsilon bnd)
    (hεA : ∀ i' : c.ι, (c.A.test i').geometry.epsilon bnd = (c.A.test (i 0)).geometry.epsilon bnd)
    {δ : ℝ} (hδ₁ : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx (l : Fin m), δ ≤ (T₁ x hx).epsilon l / 2)
    (hδ₂ : ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy (l : Fin m), δ ≤ (T₂ y hy).epsilon l / 2)
    {M : ℕ} (hM₁ : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx, N₁ x hx ≤ M)
    (hM₂ : ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy, N₂ y hy ≤ M) {ψ₃ : ℕ → ℕ} (hψ₃ : StrictMono ψ₃)
    (small : ∀ q, M ≤ q → (c.A.test (i (ψ₁ q))).geometry.error.value (z (ψ₁ q)).re ≤ 1 / 10 ∧
      (∀ l : Fin m, (c.A.test (i (ψ₁ q))).path.rate l (z (ψ₁ q)).re * Real.cos (lateralSign sign *
          (((c.A.test (i (ψ₁ q))).geometry.determination sign l).logarithm l
            (atHeight sign (z (ψ₁ q)).re (((c.A.test (i (ψ₁ q))).geometry.room sign l).side (z (ψ₁ q)).re))).im) ≤ δ) ∧
      ∀ l : Fin m, (Tt q).path.rate l (z (ψ₁ q)).re * Real.cos (lateralSign sign *
          (((Tt q).geometry.determination sign l).logarithm l
            (atHeight sign (z (ψ₁ q)).re (((Tt q).geometry.room sign l).side (z (ψ₁ q)).re))).im) ≤ δ)
    (below : ∀ q, ∃ x ∈ bandLeaves Dc L x₀ sign j r a, ∃ hx : x ∈ S,
      signedHeight sign (z (ψ₁ (ψ₃ q + M))) ≤
        (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).good (z (ψ₁ (ψ₃ q + M))).re +
        (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).collarWidth
          (z (ψ₁ (ψ₃ q + M))).re) :
    (∀ q, z (ψ₁ (ψ₃ q + M)) ∈ ((c.O.family.test (i (ψ₁ (ψ₃ q + M)))).geometry.room sign bnd).fringe) ∧
      LeafPlacedAtUsing mode c Dc x₀ sign bnd (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) ∧
      PrefixLeavesPlaced c Dc L a' sign bnd r' (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) := by
  have hbp : bnd < lastBand hm := Fin.lt_def.mpr (by simp only [lastBand]; omega)
  -- the first leaves read through the tests at the reindexed points
  have first : ∀ q, ∃ x ∈ bandLeaves Dc L x₀ sign j r a, ∃ hx : x ∈ S,
      LeafAt ((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))) (Tt (ψ₃ q + M)) (c.seed (i (ψ₁ (ψ₃ q + M)))).lift sign j
          (z (ψ₁ (ψ₃ q + M))) ∧
        signedHeight sign (z (ψ₁ (ψ₃ q + M))) ≤
          (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).good
            (z (ψ₁ (ψ₃ q + M))).re +
          (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).collarWidth
            (z (ψ₁ (ψ₃ q + M))).re := by
    intro q
    obtain ⟨x, hxs, hx, hbelow⟩ := below q
    have e' : ψ₃ q + (M - N₁ x hx) + N₁ x hx = ψ₃ q + M := by have := hM₁ x hxs hx; omega
    have leaf := (per₁ x hx (ψ₃ q + (M - N₁ x hx))).2
    rw [e'] at leaf
    exact ⟨x, hxs, hx, leaf, hbelow⟩
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨x, hxs, hx, leaf, hbelow⟩ := first q
    obtain ⟨errA, cosO, cosT⟩ := small (ψ₃ q + M) (Nat.le_add_left _ _)
    refine c.fringe_of_below Dc hj (inside _) errA hC₁ (certT _) _ hbp leaf hbelow ?_ (fun l _ => ?_)
    · rw [(T₁ x hx).epsilon_fixed]
      exact (cosO bnd).trans (hδ₁ x hxs hx bnd)
    · rw [(T₁ x hx).epsilon_fixed]
      exact (cosT l).trans (hδ₁ x hxs hx l)
  have key : ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy : y ∈ S,
      ∃ T' : ControlledTerminalFamily (Dc.data y.1).pathSupply (lastBand hm) y.2.1 y.2.2 (Nat.sub_add_cancel hm),
        mode.carried T' ∧ ∀ q, (z (ψ₁ (ψ₃ q + M))).re = T'.anchor q ∧
          SourcePointClauses (c.O.family.test (i (ψ₁ (ψ₃ q + M)))) (c.O.evaluation (i (ψ₁ (ψ₃ q + M))))
            (T'.isolated q) sign bnd (z (ψ₁ (ψ₃ q + M))) (prefixCoefficients y.2.1 bnd) ∧
          TerminalPlace (T'.isolated q) sign bnd (z (ψ₁ (ψ₃ q + M))) := by
    intro y hys hy
    obtain ⟨T', heps, reindexStrip, per'⟩ := shifted_leafUsing (mode := mode) (T₂ y hy) Tt (fun q => (c.seed (i (ψ₁ q))).lift) sign j
      (fun q => z (ψ₁ q)) (hM₂ y hys hy) (per₂ y hy) hψ₃
    refine ⟨T', reindexStrip (carried_of_leaf (mode := mode) (T₂ y hy) Tt (fun q => (c.seed (i (ψ₁ q))).lift) sign j
      (fun q => z (ψ₁ q)) (per₂ y hy) strip (back₂ y hy) recedeT), fun q => ⟨(per' q).1, ?_⟩⟩
    obtain ⟨x, hxs, hx, leaf, hbelow⟩ := first q
    obtain ⟨-, -, cosT⟩ := small (ψ₃ q + M) (Nat.le_add_left _ _)
    refine c.placed_of_quarter Dc hj (inside _) hC₁ (certT _) _ hbp leaf (T'.isolated q) hbp (per' q).2 hbelow
      ?_ ?_ (fun l _ => ?_)
    · rw [T'.epsilon_fixed, heps, (T₁ x hx).epsilon_fixed]
      exact angleQ x hxs hx y hys hy
    · rw [T'.epsilon_fixed, heps, hεA]
      exact angleB y hy
    · rw [T'.epsilon_fixed, heps]
      exact (cosT l).trans (hδ₂ y hys hy l)
  refine ⟨key x₀ (Or.inl rfl) (hS (Or.inl rfl)), ?_⟩
  intro w α hw hreach hfn hnp
  have hys : (w, (readLeaf hm bnd α r' a').1, (readLeaf hm bnd α r' a').2) ∈
      bandLeaves Dc L x₀ sign bnd r' a' := Or.inr ⟨w, α, hw, hreach, hfn, hnp, rfl⟩
  obtain ⟨T', -, hT'⟩ := key _ hys (hS hys)
  exact ⟨lastBand hm, Nat.sub_add_cancel hm, _, _, T', hbp.le, readLeaf_prefix hm bnd α r' a',
    readLeaf_shape hm bnd α a', fun q => ⟨(hT' q).1,
      SourcePointClauses.of_eq (readLeaf_prefix hm bnd α r' a') (hT' q).2.1, (hT' q).2.2⟩⟩


theorem CoreConfiguration.placedB_of_joint (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val)
    (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q)) {ψ₁ : ℕ → ℕ}
    {C₁ : PacketCore Tag F n b} (hC₁ : C₁.logarithm = C.logarithm) {R₁ : PacketRequest m n k b}
    (Tt : ℕ → PacketTest F n b R₁) (ET : ∀ q, PacketEvaluation C₁ (Tt q))
    (certT : ∀ q, CertifiedPointAt (c.A.test (i (ψ₁ q))) (c.seed (i (ψ₁ q))).lift (Tt q) (ET q) sign j (z (ψ₁ q)))
    (slowT : SlowTests Tt) {Lc : ℝ} (recedeT : ∀ q, (Tt q).workingAnchor + Lc ≤ (z (ψ₁ q)).re)
    {L : ℕ} {x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} {S : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)} {r r' : Fin m}
    {a a' : ℝ} (hS : bandLeaves Dc L x₀ sign bnd r' a' ⊆ S)
    (N₁ : ∀ x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ, x ∈ S → ℕ)
    (T₁ : ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm))
    (per₁ : ∀ x hx q, (T₁ x hx).anchor q = (z (ψ₁ (q + N₁ x hx))).re ∧
      LeafAt ((T₁ x hx).isolated q) (Tt (q + N₁ x hx)) (c.seed (i (ψ₁ (q + N₁ x hx)))).lift sign j
        (z (ψ₁ (q + N₁ x hx))))
    (N₂ : ∀ x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ, x ∈ S → ℕ)
    (T₂ : ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2 (Nat.sub_add_cancel hm))
    (per₂ : ∀ x hx q, (T₂ x hx).anchor q = (z (ψ₁ (q + N₂ x hx))).re ∧
      LeafAt ((T₂ x hx).isolated q) (Tt (q + N₂ x hx)) (c.seed (i (ψ₁ (q + N₂ x hx)))).lift sign j
        (z (ψ₁ (q + N₂ x hx))))
    (back₂ : ∀ x hx, (T₂ x hx).backstep ≤ Lc)
    (angleQ : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx, ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy,
      4 * (T₂ y hy).epsilon bnd ≤ (T₁ x hx).epsilon bnd)
    (angleB : ∀ y hy, 2 * (T₂ y hy).epsilon bnd ≤ (c.A.test (i 0)).geometry.epsilon bnd)
    (hεA : ∀ i' : c.ι, (c.A.test i').geometry.epsilon bnd = (c.A.test (i 0)).geometry.epsilon bnd)
    {δ : ℝ} (hδ₁ : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx (l : Fin m), δ ≤ (T₁ x hx).epsilon l / 2)
    (hδ₂ : ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy (l : Fin m), δ ≤ (T₂ y hy).epsilon l / 2)
    {M : ℕ} (hM₁ : ∀ x ∈ bandLeaves Dc L x₀ sign j r a, ∀ hx, N₁ x hx ≤ M)
    (hM₂ : ∀ y ∈ bandLeaves Dc L x₀ sign bnd r' a', ∀ hy, N₂ y hy ≤ M) {ψ₃ : ℕ → ℕ} (hψ₃ : StrictMono ψ₃)
    (small : ∀ q, M ≤ q → (c.A.test (i (ψ₁ q))).geometry.error.value (z (ψ₁ q)).re ≤ 1 / 10 ∧
      (∀ l : Fin m, (c.A.test (i (ψ₁ q))).path.rate l (z (ψ₁ q)).re * Real.cos (lateralSign sign *
          (((c.A.test (i (ψ₁ q))).geometry.determination sign l).logarithm l
            (atHeight sign (z (ψ₁ q)).re (((c.A.test (i (ψ₁ q))).geometry.room sign l).side (z (ψ₁ q)).re))).im) ≤ δ) ∧
      ∀ l : Fin m, (Tt q).path.rate l (z (ψ₁ q)).re * Real.cos (lateralSign sign *
          (((Tt q).geometry.determination sign l).logarithm l
            (atHeight sign (z (ψ₁ q)).re (((Tt q).geometry.room sign l).side (z (ψ₁ q)).re))).im) ≤ δ)
    (below : ∀ q, ∃ x ∈ bandLeaves Dc L x₀ sign j r a, ∃ hx : x ∈ S,
      signedHeight sign (z (ψ₁ (ψ₃ q + M))) ≤
        (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).good (z (ψ₁ (ψ₃ q + M))).re +
        (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).collarWidth
          (z (ψ₁ (ψ₃ q + M))).re) :
    (∀ q, z (ψ₁ (ψ₃ q + M)) ∈ ((c.O.family.test (i (ψ₁ (ψ₃ q + M)))).geometry.room sign bnd).fringe) ∧
      LeafPlacedAt c Dc x₀ sign bnd (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) ∧
      PrefixLeavesPlaced c Dc L a' sign bnd r' (fun q => i (ψ₁ (ψ₃ q + M))) (fun q => z (ψ₁ (ψ₃ q + M))) :=
  c.placedB_of_jointUsing (mode := .slow) Dc hj i z inside hC₁ Tt ET certT slowT recedeT hS N₁ T₁ per₁ N₂ T₂
    per₂ back₂ angleQ angleB hεA hδ₁ hδ₂ hM₁ hM₂ hψ₃ small below

#print axioms CoreConfiguration.placedA_of_jointUsing
#print axioms CoreConfiguration.placedB_of_jointUsing
#print axioms shifted_leaf
#print axioms slowCarried_of_leaf
#print axioms LeafPlacedAt.zero
#print axioms LeafPlacedAt.freeAt
#print axioms CoreConfiguration.placedA_of_joint
#print axioms CoreConfiguration.placedB_of_joint

end Hilbert16.CleanRoom
