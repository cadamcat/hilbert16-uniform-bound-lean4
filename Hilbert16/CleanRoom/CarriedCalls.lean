import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedCalls
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontSignatures
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
/-! # The argument tuples inside a finite formula

Identify original operands by their values after expanding the
named monomials. Require every old call to occur and account for
every new call. Products can repeat calls. A regular reciprocal
of a Taylor correction has constant argument germ one.
Source: `05-elimination.tex:264–281,295–317,408–423,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}
  {u : ℝ} {extra : List AnalyticProfile}

namespace AnalyticSite

abbrev operation (U : Endpoint source) := AnalyticCall (U.d + 1) U.n U.m U.k

def carries (u : ℝ) (U E : Endpoint source) (op : operation U) (t : operation E) : Prop :=
  let names := Factors.named U.m U.instructions
  ∀ old : operation U, old.expose names = op.expose names →
    Stage.wellFormed U.slots U.anchors (.analytic old.arity old.eval old.room old.args) →
    carried u ⟨U, old⟩ ⟨E, t⟩

def covers (u : ℝ) (U E : Endpoint source) (extra : List AnalyticProfile)
    (xs : List (operation U)) (ys : List (operation E)) : Prop :=
  (∀ op ∈ xs, ∃ t ∈ ys, carries u U E op t) ∧
  ∀ t ∈ ys, (∃ op ∈ xs, carries u U E op t) ∨ ∃ a ∈ extra, (mk E t).profile = some a

variable {xs xs' : List (operation U)} {ys ys' : List (operation E)}

theorem covers.nil : covers u U E extra [] [] := by simp [covers]

theorem covers.singleton {op : operation U} {t : operation E} (h : carries u U E op t) :
    covers u U E extra [op] [t] := by simp [covers, h]

theorem covers.append (one : covers u U E extra xs ys) (two : covers u U E extra xs' ys') :
    covers u U E extra (xs ++ xs') (ys ++ ys') := by
  constructor
  · intro op mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨t, seen, same⟩ := one.1 op left
      exact ⟨t, List.mem_append_left _ seen, same⟩
    obtain ⟨t, seen, same⟩ := two.1 op right
    exact ⟨t, List.mem_append_right _ seen, same⟩
  · intro t mem
    rcases List.mem_append.mp mem with left | right
    · exact (one.2 t left).imp_left fun ⟨op, seen, same⟩ => ⟨op, List.mem_append_left _ seen, same⟩
    exact (two.2 t right).imp_left fun ⟨op, seen, same⟩ => ⟨op, List.mem_append_right _ seen, same⟩

theorem covers.family {s : ℕ} {as : Fin s → List (operation U)} {bs : Fin s → List (operation E)}
    (each : ∀ i, covers u U E extra (as i) (bs i)) :
    covers u U E extra (List.ofFn as).flatten (List.ofFn bs).flatten := by
  induction s with
  | zero => simpa only [List.ofFn_zero, List.flatten_nil] using (covers.nil (u := u) (U := U)
      (E := E) (extra := extra))
  | succ s ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    exact (each 0).append (ih (fun i => each i.succ))

theorem covers.distribute (f : U.Expression)
    (h : covers u U E extra (f.exposed U.instructions).collected.calls ys) :
    covers u U E extra f.calls ys := by
  let names := Factors.named U.m U.instructions
  have move (op : operation U) (t : operation E) (same : carries u U E (op.expose names) t) :
      carries u U E op t :=
    fun z eq => same z (eq.trans (op.expose_twice names).symm)
  constructor
  · intro op mem
    obtain ⟨t, seen, same⟩ := h.1 (op.expose names)
      ((PacketFormula.mem_calls_distributed names).mpr ⟨op, mem, rfl⟩)
    exact ⟨t, seen, move op t same⟩
  · intro t mem
    refine (h.2 t mem).imp_left ?_
    rintro ⟨z, hz, eq⟩
    obtain ⟨op, ho, rfl⟩ := (PacketFormula.mem_calls_distributed names).mp hz
    exact ⟨op, ho, move op t eq⟩

theorem covers.enlarge {more : List AnalyticProfile} (h : covers u U E extra xs ys)
    (sub : extra ⊆ more) : covers u U E more xs ys :=
  ⟨h.1, fun t mem => (h.2 t mem).imp_right fun ⟨a, ha, eq⟩ => ⟨a, sub ha, eq⟩⟩

#print axioms covers.append
#print axioms covers.family
#print axioms covers.distribute

end AnalyticSite
end Hilbert16.CleanRoom
