import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledChartAppend
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
/-! # The actual formed atom on the common scheduled product -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Record the original selected occurrences and the new final member on
its actual common recut. Source: `04-calculus.tex:223–241,409–429`. -/
theorem scheduledRecorded_of_append_selected {t : ℕ} {X : Fin (s + 1) → PacketCore Tag F n b}
    {Z₀ : Fin t → FrameAtom (X 0)}
    (out : FrameAtom (X 0)) (index : Fin (s + 1) → Fin t) (same : ∀ i, (Z₀ (index i)).core = X i)
    (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness
      (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    {chart : ServedChart (X 0)} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (law : ScheduledPreparedFiniteListLaw chart near order (Fin.snoc Z₀ out))
    (measured : MeasuredOn chart (Fin.snoc Z₀ out))
    (data : ∀ e : Fin (t + 1), UniformDatumLaw (Fin.snoc (α := fun _ => FrameAtom (X 0)) Z₀ out e).core) :
    ScheduledPreparedRecorded (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) ∧
    ScheduledPreparedListedOn (chart.recut (inside 0)) near order
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  let Z : Fin (t + 1) → FrameAtom (X 0) := Fin.snoc Z₀ out
  let U := out.core.ordinaryDomain
  let V := out.core.freeDomain
  have above (e : Fin t) : (Z e.castSucc).core = (Z₀ e).core :=
    congrArg FrameAtom.core (Fin.snoc_castSucc (α := fun _ => FrameAtom (X 0)) out Z₀ e)
  have last : (Z (Fin.last t)).core = out.core :=
    congrArg FrameAtom.core (Fin.snoc_last (α := fun _ => FrameAtom (X 0)) out Z₀)
  have own : Inside out.core U V :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open,
      fun x hx => (out.core.real_domain_product x).mpr hx⟩
  have cut (i : Fin (t + 1)) : Inside (Z i).core U V := by
    induction i using Fin.lastCases with
    | last => exact last.symm ▸ own
    | cast e =>
      exact (above e).symm ▸ ⟨own.1, own.2.1, own.2.2.1, (inside 0).2.2.2.trans (rooms e)⟩
  have finite := law.recut (inside 0) cut ⟨_, (regime.admissible 0).2⟩
  have recutLaw : ScheduledPreparedListedLaw (recut (X 0) U V (inside 0))
      (fun e => recutAtom (Z e) (inside 0) (cut e)) :=
    ⟨chart.recut (inside 0), near, order, finite, ⟨regime⟩,
      measured.recut (inside 0) cut ⟨_, (regime.admissible 0).2⟩, (index 0).castSucc,
      recut_congr ((above (index 0)).trans (same 0)) (cut _)⟩
  have recutData := uniformMembers_recut (members := Z) (inside 0) cut regime data
  let visible : Fin (s + 1 + 1) → Fin (t + 1) :=
    Fin.snoc (fun e => (index e).castSucc) (Fin.last t)
  suffices agrees : ∀ i, recut (Z (visible i)).core U V (cut (visible i)) =
      (Fin.snoc (α := fun _ => PacketCore Tag F n b) (fun j => recut (X j) U V (inside j)) out.core i) from
    ⟨⟨t + 1, _, visible, agrees, fun _ => Subset.rfl, recutLaw, recutLaw.recuts, recutData⟩,
      ⟨t + 1, _, visible, agrees, fun _ => Subset.rfl, finite⟩⟩
  intro i
  show recut (Z (visible i)).core U V (cut (visible i)) = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last (α := fun _ => PacketCore Tag F n b)]
    have hv : visible (Fin.last (s + 1)) = Fin.last t := Fin.snoc_last _ _
    generalize visible (Fin.last (s + 1)) = a at hv ⊢
    subst hv
    exact (recut_congr last (cut _)).trans (recut_self _ _)
  | cast e =>
    rw [Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b)]
    have hv : visible e.castSucc = (index e).castSucc := Fin.snoc_castSucc _ _ _
    generalize visible e.castSucc = a at hv ⊢
    subst hv
    exact recut_congr ((above (index e)).trans (same e)) (cut _)

#print axioms scheduledRecorded_of_append_selected

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}

/-- The selected occurrences in their common frame before a local
operation. The power may have decreased along earlier restrictions. -/
structure ChartOperands (S : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core) (order : ℕ) where
  power : ℝ
  low : 2 < power
  high : power ≤ V.power
  near : ℕ → Set (ComplexSpace n)
  count : ℕ
  members : Fin count → FrameAtom (S.fields 0).core
  index : Fin (S.count + 1) → Fin count
  member_eq : ∀ i, (members (index i)).core = (S.fields i).core
  room : ∀ e, (S.fields 0).core.realDomain ⊆ (members e).core.realDomain
  law : ScheduledPreparedFiniteListLaw ((V.restrict S.context).atPower power low high) near order members

theorem ListedBelow.operands {S : ScheduledPreparedState Y B} (listed : S.ListedBelow V order) :
    Nonempty (S.ChartOperands V order) := by
  obtain ⟨power, low, high, near, count, members, index, same, room, law⟩ := listed
  exact ⟨⟨power, low, high, near, count, members, index, same, room, law⟩⟩

/-- The actual new member has scheduled answers and individual data
for the selected list, prior to restriction to its own real room. -/
def ChartOperands.Forms {S : ScheduledPreparedState Y B} (input : S.ChartOperands V order)
    (out : FrameAtom (S.fields 0).core) : Prop :=
  ScheduledPreparedFiniteListLaw ((V.restrict S.context).atPower input.power input.low input.high)
    input.near order (Fin.snoc input.members out) ∧
  MeasuredOn ((V.restrict S.context).atPower input.power input.low input.high) (Fin.snoc input.members out) ∧
  ∀ e : Fin (input.count + 1),
    UniformDatumLaw (Fin.snoc (α := fun _ => FrameAtom (S.fields 0).core) input.members out e).core

/-- The real identity of the appended atom gives the result on its
own product. The common restriction carries the same old slots, marks
and coherence order as the selected answers.
Source: `04-calculus.tex:197–241,409–429,623–652`. -/
theorem readOnFormedAtom {S : ScheduledPreparedState Y B} (input : S.ChartOperands V order)
    {v : Space (n + k) → ℝ} (out : FrameAtom (S.fields 0).core) (formed : input.Forms out)
    (restrict : PacketRestriction (S.fields 0).core out.core)
    (actual : EqOn out.core.realFunction (fun x => (v x : ℂ)) out.core.realDomain) :
    S.ReadsOnChart V order v := by
  have inside (i : Fin (S.count + 1)) :
      Inside (S.fields i).core out.core.ordinaryDomain out.core.freeDomain :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open, fun x hx =>
      (S.ready.2.2.2 i).symm.subset (restrict.real_subset ((out.core.real_domain_product x).mpr hx))⟩
  have cut : PacketRestriction (S.fields 0).core (recut (S.fields 0).core _ _ (inside 0)) := by
    refine ⟨rfl, rfl, rfl, rfl, (inside 0).2.2.2, fun R => ?_⟩
    obtain ⟨Q, paid, enters⟩ := restrict.cofinal R
    exact ⟨Q, paid, fun T => (enters T).mono fun _ hx => (out.core.real_domain_product _).mp hx⟩
  obtain ⟨_, regime, _⟩ := packetRestriction_regime_tail_exists cut S.regime
    (PacketRequest.nonempty m n k b).some
  obtain ⟨record, served⟩ := scheduledRecorded_of_append_selected
    (X := fun i => (S.fields i).core) out input.index input.member_eq input.room inside regime formed.1 formed.2.1 formed.2.2
  have complex : ComplexDatumLaw out.core := by
    simpa only [Fin.snoc_last] using record.complex (Fin.last (S.count + 1))
  let Q := realize out.core complex (fun x hx => by rw [actual hx, Complex.ofReal_im])
  have real : EqOn Q.value v out.core.realDomain := fun _ hx =>
    (congrArg Complex.re (actual hx)).trans (Complex.ofReal_re _)
  exact S.readsOnChart_of_listedAppend V order input.low input.high Q restrict real inside record served

#print axioms readOnFormedAtom

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
