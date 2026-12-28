import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositivePrefixSource
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The source of the prefixed leaves from certified families

The source of the prefixed leaves asks, for a negative prefix `α` of a band `j`, a band `r` from `j` on and an exponent
`a`, a terminal family at a leaf with the prefix `α`, zero up to the last band except `a` at `r` (or the last exponent
`a` when `r` is the last band). The leaf is fixed by these data; certified families of the derivative data through the
points and terminal families at the leaf along them give the source. Source: `03-separation.tex:1128–1209`; `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The leaf of a prefix `α` of band `j`, a band `r` and an exponent `a`: the prefix before `j`, then zero except `a`
at `r` below the last band (last exponent zero), or zero with the last exponent `a` when `r` is the last band. -/
def prefixLeaf (h : 0 < m) (j : Fin m) (α : Space j.val) (r : Fin m) (a : ℝ) : Space m × ℝ :=
  if r < lastBand h then
    (fun i => if hi : i.val < j.val then α ⟨i.val, hi⟩ else (Pi.single r a : Space m) i, 0)
  else (fun i => if hi : i.val < j.val then α ⟨i.val, hi⟩ else 0, a)

/-- The source of the prefixed leaves from certified families of the derivative data through the points and terminal
families at the prefixed leaves along them.
Source: `03-separation.tex:1128–1209`; `04-calculus.tex:504–534`. -/
theorem CoreConfiguration.insidePrefixSource_of_certified (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (hcert : ∀ w, w.length ≤ wordBound c.request' → CertifiedAlong c (Dc.data w) Lf Lc)
    (hterm : ∀ (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ wordBound c.request' →
      ∀ (j : Fin m) (α : Space j.val), FirstNegative α →
      ∀ r : Fin m, j ≤ r → ∀ (a : ℝ) (R₀ : PacketRequest m n k b), R₀.retainedJoins = ∅ →
      TerminalAlongCertified (Dc.data w) R₀ (lastBand hm) (Nat.sub_add_cancel hm) (prefixLeaf hm j α r a).1
        (prefixLeaf hm j α r a).2 Lc) :
    InsidePrefixSource c Dc far Lf := by
  intro w hw sign j α _ hneg r hjr a i z inside ready lead
  have hrp : r ≤ lastBand hm := Fin.le_def.mpr (by simp only; omega)
  have hjp : j ≤ lastBand hm := hjr.trans hrp
  obtain ⟨ψ, T, hψ, per⟩ := c.sourceAt_of_certified Dc w (hcert w hw) (hterm w hw j α hneg r hjr a)
    sign j hjp i z inside ready lead
  have hpre : prefixCoefficients (prefixLeaf hm j α r a).1 j = α := by
    funext i'
    have hi : i'.val < j.val := i'.isLt
    unfold prefixLeaf prefixCoefficients
    split_ifs <;> exact dif_pos hi
  refine ⟨ψ, lastBand hm, Nat.sub_add_cancel hm, (prefixLeaf hm j α r a).1, (prefixLeaf hm j α r a).2, T, hψ, hjp,
    hpre, ?_, fun q => ⟨(per q).1, ?_⟩⟩
  · by_cases hr : r < lastBand hm
    · refine Or.inl ⟨hr, fun i' hji _ => ?_, by unfold prefixLeaf; rw [if_pos hr]⟩
      unfold prefixLeaf
      rw [if_pos hr]
      exact dif_neg (not_lt.mpr (Fin.le_def.mp hji))
    · refine Or.inr ⟨le_antisymm hrp (not_lt.mp hr), fun i' hji _ => ?_, by unfold prefixLeaf; rw [if_neg hr]⟩
      unfold prefixLeaf
      rw [if_neg hr]
      exact dif_neg (not_lt.mpr (Fin.le_def.mp hji))
  · have key : ∀ μ : Space j.val, μ = α →
        SourcePointClauses (c.O.family.test (i (ψ q))) (c.O.evaluation (i (ψ q))) (T.isolated q) sign j (z (ψ q)) μ →
        SourcePointClauses (c.O.family.test (i (ψ q))) (c.O.evaluation (i (ψ q))) (T.isolated q) sign j (z (ψ q)) α := by
      rintro μ rfl h
      exact h
    exact key _ hpre (per q).2

#print axioms CoreConfiguration.insidePrefixSource_of_certified

end Hilbert16.CleanRoom
