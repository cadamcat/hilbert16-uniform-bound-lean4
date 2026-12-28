import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.SolvedColumnTails
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # A common bound for the old column sources

The old tail requests form a finite cover of the marked labels
read at the column. Each tail uses the context's own safe column,
so its size bound can use the owning scale of the target band.
Source: `03-separation.tex:149–205,1380–1392`;
`04-calculus.tex:101–127,245–313,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.OwningSymbols
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.RetestCompatibility.DerivativePassive (retainedSymbols)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}

/-- The old raws at one of the selected safe columns. The
antiholomorphic defect is carried by the original bounds. -/
def ColumnRawsPaid (A : ControlledPacketTests F b W ι) (V : PacketAtlas Tag F n b)
    (labels : Finset (Bool × PacketLabel m)) (mark : ι → Bool → Fin m → Tag)
    (safe : ι → ℝ → Prop) (d : ℕ) (H : RateThreshold m) (K : ℝ) : Prop :=
  ∀ i u, safe i u → ∀ sign j (α : Space j.val) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
    (A.test i).InWindow H z.re → ColumnPoint (A.test i) u sign j z →
    (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ labels →
    ∀ {size mass : ℝ}, LiftedBound (V.raw sign ⟨j.castSucc, α⟩) (mark i sign j) ((A.test i).input z) d size mass →
      LiftedBound (V.raw sign ⟨j.castSucc, α⟩) (mark i sign j) ((A.test i).input z) d
        (Real.exp (K * (((A.test i).geometry.determination sign j).scale j z).re)) mass

namespace ColumnRawsPaid

variable {V : PacketAtlas Tag F n b} {labels : Finset (Bool × PacketLabel m)} {mark : ι → Bool → Fin m → Tag}
  {safe : ι → ℝ → Prop} {d : ℕ} {H H' : RateThreshold m} {K K' : ℝ}

theorem mono (paid : ColumnRawsPaid A V labels mark safe d H K)
    (gate : ∀ i t, H'.Ready (A.test i).path t → H.Ready (A.test i).path t) (price : K ≤ K') :
    ColumnRawsPaid A V labels mark safe d H' K' := by
  intro i u good sign j α z band ready point listed size mass prior
  have large := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right price ((A.test i).geometry.scale_re_positive le_rfl band.1).le)
  exact (paid i u good sign j α z band ⟨ready.1, gate i _ ready.2⟩ point listed prior).mono le_rfl large le_rfl

theorem of_cover {σ : Type} {part : σ → Finset (Bool × PacketLabel m)}
    (cover : ∀ y ∈ labels, ∃ a, y ∈ part a)
    (paid : ∀ a, ColumnRawsPaid A V (part a) mark safe d H K) :
    ColumnRawsPaid A V labels mark safe d H K := by
  intro i u good sign j α z band ready point listed size mass prior
  obtain ⟨a, read⟩ := cover _ listed
  exact paid a i u good sign j α z band ready point read prior

end ColumnRawsPaid

/-- Finitely many old source bounds can use a common threshold and
a single positive price on the actual old family. -/
theorem exists_common_column_raws {σ : Type} [Finite σ] (V : σ → PacketAtlas Tag F n b)
    (labels : σ → Finset (Bool × PacketLabel m)) (mark : ι → Bool → Fin m → Tag)
    (safe : ι → ℝ → Prop) (d : ℕ)
    (paid : ∀ a, ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ ColumnRawsPaid A (V a) (labels a) mark safe d H K) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ 0 < K ∧
      ∀ a, ColumnRawsPaid A (V a) (labels a) mark safe d H K := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  choose Hs Ks common read using paid
  obtain ⟨H, commonH, ready⟩ := exists_common_threshold_of_finite A Hs common
  let K := 1 + ∑ a, |Ks a|
  have K0 : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨H, K, commonH, K0, fun a => (read a).mono (fun _ _ h => ready h a) ?_⟩
  have le := Finset.single_le_sum (f := fun a => |Ks a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  exact (le_abs_self _).trans (le.trans (le_add_of_nonneg_left zero_le_one))

/-- Every chosen owning tail of a finite request reads the safe
column of the same original context occurrence. -/
theorem exists_column_raws_of_symbol_requests {C C' : PacketCore Tag F n b} (D : ProductRoom C) (data : PacketData C)
    (context : C' = D.core) {E : ∀ i, PacketEvaluation C' (A.test i)} (B : DifferentiatedPacketBounds A E)
    {σ : Type} [Finite σ] (owner : σ → Fin m) (slot : σ → ComplexDerivativeSlot (n + k))
    (labels : σ → Finset (Bool × PacketLabel m)) (mark : ι → Bool → Fin m → Tag) (lifts : ∀ i, (E i).lift = mark i)
    (common : CommonFar A A.threshold) (d : ℕ)
    (asked : ∀ a, ∃ (R Q : PacketRequest m n k b) (tail : TailRequest (owner a) R) (K : ℝ),
      let T := retainedSymbols C data (owner a) (slot a)
      Q.GrowthExtension R ∧ TailUsesGuarded R ∧ (T.demand R tail).Refines W ∧
      PacketLabelGrowth A E (T.demand R tail) K ∧ T.sideNeed R K ≤ R.minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) ∧ labels a ⊆ Q.labels) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ 0 < K ∧ ∀ a,
      ColumnRawsPaid A (retainedSymbols C data (owner a) (slot a)).atlas (labels a) mark
        (fun i u => SafeColumn (E i) B.threshold B.constant u) d H K := by
  subst C'
  refine exists_common_column_raws _ labels mark _ d fun a => ?_
  obtain ⟨R, Q, tail, K, extension, guarded, pays, growth, side, words, subset⟩ := asked a
  obtain ⟨H, K', commonH, _, read⟩ := exists_retained_symbol_column_payments D data B tail extension guarded pays common growth side words
  refine ⟨H, K', commonH, fun i u safe sign j α z band ready point listed size mass prior => ?_⟩
  exact read i u safe sign j α z band ready point (subset listed) _ _ size mass (congrFun (congrFun (lifts i) sign) j) rfl prior

#print axioms ColumnRawsPaid.of_cover
#print axioms exists_common_column_raws
#print axioms exists_column_raws_of_symbol_requests

end Hilbert16.CleanRoom.Series
