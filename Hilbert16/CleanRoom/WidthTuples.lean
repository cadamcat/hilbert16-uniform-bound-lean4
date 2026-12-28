import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.TrackingLimit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Argument germs on the original slots after a store

The old slot readings are unchanged and the current scales
agree on the real room left by the store. Read each analytic
argument there with its ordinary input varying in a fixed ball.
Uniqueness of the ordinary limit gives equality on both signs.
Source: `04-calculus.tex:197–209,223–241,607–615`,
`05-elimination.tex:233–245,254–269,408–423,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d l : ℕ}

def AnalyticCall.shiftSlots (τ : Fin d → Fin l) (op : AnalyticCall d n m k) :
    AnalyticCall l n m k :=
  ⟨op.arity, op.eval, op.room, fun j => (op.args j).map τ id id id⟩

theorem PacketFormula.calls_shiftSlots (τ : Fin d → Fin l) (f : PacketFormula d n m k) :
    (f.map τ id id id).calls = f.calls.map (AnalyticCall.shiftSlots τ) := by
  induction f with
  | analytic s G O fs ih =>
    simp only [calls, map, List.map_append, List.map_flatten, List.map_ofFn,
      Function.comp_def, ih, List.map_cons, List.map_nil]
    rfl
  | _ => simp [map, calls, List.map_append, *]

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def Endpoint.argumentList (U : Endpoint source) (f : U.Expression) :=
  f.calls.filterMap fun op => (AnalyticSite.mk U op).profile

namespace StageHistory

variable {Tag : Type} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {Z : Fin (l + 1) → RealPacketField Tag F n b} {W : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (K : StageHistory source Z W)
  {s : ℕ → ℕ} {τ : Fin (d + 1) → Fin (l + 1)}

theorem positive_arguments (calculus : Packages.FormulaPacketClosure source)
    (op : AnalyticCall (d + 1) n m k)
    (valid : Stage.wellFormed Y B (.analytic op.arity op.eval op.room op.args)) :
    ∃ ok : ∀ i, (H.packet (op.args i)).isSome,
      ∀ i, ((H.packet (op.args i)).get (ok i)).Positive := by
  obtain ⟨_, _, _, ready, bound, _⟩ := valid
  have each (i) : ∃ ok : (H.packet (op.args i)).isSome,
      ((H.packet (op.args i)).get ok).Positive := by
    obtain ⟨ok, result, _⟩ := (calculus.1 H.endpoint).1 (op.args i) (ready i)
    exact ⟨ok, result.2.2.2 (bound i)⟩
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec⟩

theorem coefficient_on_tail (large : Tendsto s atTop atTop)
    (tail : ∀ i, W.point i = B.point (s i))
    {f : PacketFormula (d + 1) n m k} {g : PacketFormula (l + 1) n m k}
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (ok' : (K.packet g).isSome) (pos' : ((K.packet g).get ok').Positive)
    (equal : EqOn (K.value g) (H.value f) (Z 0).core.realDomain) (sign : Bool) :
    (((K.packet g).get ok').core.tree.array sign).coeff 0 =
      (((H.packet f).get ok).core.tree.array sign).coeff 0 := by
  obtain ⟨L⟩ := H.formula_limit f ok pos
  obtain ⟨M⟩ := K.formula_limit g ok' pos'
  have old := (H.packet_result f (Option.some_get ok).symm).pointwise_limit L
  have new := (K.packet_result g (Option.some_get ok').symm).pointwise_limit M
  rw [L.zero_coefficient, M.zero_coefficient]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [old, new, (Z 0).core.ordinaryDomain_open.mem_nhds
    (Z 0).core.ordinary_contains] with t first second ht
  apply congrArg Complex.ofReal
  refine tendsto_nhds_unique second ((first.comp large).congr ?_)
  intro i
  have inside : Fin.append t (packetFreeInput (W.point i)) ∈ (Z 0).core.realDomain := by
    apply ((Z 0).core.real_domain_product _).mpr
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨ht, (((Z 0).core.real_domain_product _).mp (W.admissible i)).2⟩
  rw [equal inside, tail]
  rfl

theorem profile_on_tail (calculus : Packages.FormulaPacketClosure source)
    (large : Tendsto s atTop atTop) (tail : ∀ i, W.point i = B.point (s i))
    (base : ∀ i, (Z (τ i)).value = (Y i).value)
    (scale : EqOn (Z 0).scale (Y 0).scale (Z 0).core.realDomain)
    (op : AnalyticCall (d + 1) n m k)
    (valid : Stage.wellFormed Y B (.analytic op.arity op.eval op.room op.args))
    (good : Stage.wellFormed Z W (.analytic op.arity op.eval op.room (op.shiftSlots τ).args)) :
    (AnalyticSite.mk K.endpoint (op.shiftSlots τ)).profile =
      (AnalyticSite.mk H.endpoint op).profile := by
  obtain ⟨ok, pos⟩ := H.positive_arguments calculus op valid
  obtain ⟨ok', pos'⟩ := K.positive_arguments calculus (op.shiftSlots τ) good
  refine (AnalyticSite.profile_values (E := K.endpoint) (fs := (op.shiftSlots τ).args)
    op.eval op.room ok').trans (Eq.trans ?_
      (AnalyticSite.profile_values (E := H.endpoint) (fs := op.args) op.eval op.room ok).symm)
  refine congrArg (fun z => some (AnalyticProfile.mk n b op.arity z)) (funext fun i => funext fun sign => ?_)
  exact H.coefficient_on_tail K large tail (ok i) (pos i) (ok' i) (pos' i)
    (PacketFormula.eval_map_eqOn τ (base := fun i => (Y i).value) (base' := fun i => (Z i).value)
      (Z 0).core.realDomain_open base scale (op.args i)) sign

theorem arguments_on_tail (calculus : Packages.FormulaPacketClosure source)
    (large : Tendsto s atTop atTop) (tail : ∀ i, W.point i = B.point (s i))
    (base : ∀ i, (Z (τ i)).value = (Y i).value)
    (scale : EqOn (Z 0).scale (Y 0).scale (Z 0).core.realDomain)
    (f : H.endpoint.Expression)
    (valid : Stage.wellFormed Y B f)
    (good : Stage.wellFormed Z W (f.map τ id id id)) :
    K.endpoint.argumentList (f.map τ id id id) = H.endpoint.argumentList f := by
  have left := H.endpoint.calls_wellFormed f valid
  have right := K.endpoint.calls_wellFormed (f.map τ id id id) good
  erw [Endpoint.argumentList, Endpoint.argumentList, PacketFormula.calls_shiftSlots τ f, List.filterMap_map]
  apply List.filterMap_congr
  intro op mem
  apply H.profile_on_tail K calculus large tail base scale op (left _ mem)
  apply right (op.shiftSlots τ)
  erw [PacketFormula.calls_shiftSlots τ f]
  exact List.mem_map_of_mem mem

#print axioms coefficient_on_tail
#print axioms profile_on_tail
#print axioms arguments_on_tail

end StageHistory
end Hilbert16.CleanRoom
