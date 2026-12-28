import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedCoefficients
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The uniform ordinary bounds of the lower center coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z I E : Endpoint source}

/-- The root of the leading center monomial at an arbitrary
admitted independent input. -/
def ordinaryCenterScale (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (l : ℕ) (x : Space (E.n+E.k)) : ℝ :=
  Real.exp ((-(∑ j, exponentCoordinates E.m (E.firstExponent i nz) j *
    E.field.scale x j)) / ((2*l : ℕ) : ℝ))

theorem ordinaryCenterScale_pos (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (l : ℕ) (x : Space (E.n+E.k)) :
    0 < ordinaryCenterScale E i nz l x := Real.exp_pos _

theorem ordinaryCenterScale_pow (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) {l : ℕ} (hl : 0 < l) (x : Space (E.n+E.k)) :
    ordinaryCenterScale E i nz l x ^ (2*l) = E.field.monomial (E.firstExponent i nz) x := by
  rw [ordinaryCenterScale,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
  rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The nonnegative center sum divided by its first monomial is a
positive operand. Its genuine ordinary-neighborhood bound pays the
bounds of all the normalized lower directional coefficients, with
the width evaluated at the same ordinary input. -/
theorem projected.ordinary_coefficient_bounds {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (C : Segment Z I E) (hits : C.Hits)
    (nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero)
    (calculus : Packages.FormulaPacketClosure source) :
    Reached source fun Y => ∃ (z : Fin Y.n) (prior : Y.Earlier Z),
      axis X i p Y z ∧ ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
        ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
          (∀ j, dist (x (Fin.castAdd E.k j)) (E.b j) < r) →
          (∀ j, |x (Fin.natAdd E.n j) - E.anchors.point a (Fin.natAdd E.n j)| ≤ 1) →
          ∀ q < p-1,
            |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
                (Y.inputAt Z prior (C.input x)) /
              ordinaryCenterScale E (C.outputSlot j hits.slots) nz l x ^ (p-q)| ≤ K := by
  have hl := h.2.2.2.1
  have multiple := h.2.2.2.2.1
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,z,prior,axisH,read⟩ := h.center_formula_read
  let Y' := H.endpoint
  let slot := C.outputSlot j hits.slots
  let f : PacketFormula (Y'.d+1) Y'.n Y'.m Y'.k := .base (Fin.last Y'.d)
  obtain ⟨ok,pos,_,_,_,_⟩ := E.leading_normalization calculus slot nz
  obtain ⟨r,M,hr,hM,bound⟩ := E.history.words_near (E.division slot nz) ok pos 0 1
  obtain ⟨r₀,hr₀,inside⟩ := room_of_restriction
    (E.history.packet_result _ (Option.some_get ok).symm).1 E.anchors 1
  apply Y'.reached
  refine ⟨z,prior,axisH,min r r₀,max M 1,lt_min hr hr₀,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [bound,inside] with a ha room x hx ordinary free q hq
  have admitted := room x hx (fun j => (ordinary j).trans_le (min_le_right _ _)) free
  have normalizedBound : |(E.slots slot).value x / E.field.monomial (E.firstExponent slot nz) x| ≤ M := by
    have readBound := ha x admitted (fun j => (ordinary j).trans_le (min_le_left _ _)) free [] (by simp)
    change |E.history.value (E.division slot nz) x| ≤ M at readBound
    rwa [E.division_value] at readBound
  let y := Y'.inputAt Z prior (C.input x)
  let σ := ordinaryCenterScale E slot nz l x
  let v (k : Fin (p-1)) := ambientJet (List.replicate k.val (Fin.castAdd Y'.k z))
    (Y'.slots (Fin.last Y'.d)).value y / σ ^ (p-k.val)
  have readCenter : (E.slots slot).value x = Y'.history.value (f.centerSum z p l (p-1)) y := by
    rw [hits.values j x hx]
    exact read _ (hits.inside hx)
  have sum : ∑ k : Fin (p-1), v k ^ (2*(l/(p-k.val))) =
      (E.slots slot).value x / E.field.monomial (E.firstExponent slot nz) x := by
    rw [readCenter,← ordinaryCenterScale_pow E slot nz hl]
    let term (k : ℕ) := (ambientJet (List.replicate k (Fin.castAdd Y'.k z))
      (Y'.slots (Fin.last Y'.d)).value y / σ ^ (p-k)) ^ (2*(l/(p-k)))
    change ∑ k : Fin (p-1), term k.val = _
    rw [Fin.sum_univ_eq_sum_range term (p-1)]
    exact (PacketFormula.center_quotient f z (fun i => (Y'.slots i).value)
      Y'.field.scale multiple y σ).symm
  let k : Fin (p-1) := ⟨q,hq⟩
  have term : v k ^ (2*(l/(p-k.val))) ≤ M := calc
    _ ≤ ∑ j : Fin (p-1), v j ^ (2*(l/(p-j.val))) :=
      Finset.single_le_sum (fun j _ => (even_two_mul _).pow_nonneg _) (Finset.mem_univ k)
    _ ≤ M := by rw [sum]; exact (le_abs_self _).trans normalizedBound
  have divPos : 0 < l / (p-k.val) :=
    Nat.div_pos (Nat.le_of_dvd hl (multiple _ (by omega) (by omega))) (by omega)
  change |v k| ≤ max M 1
  by_cases small : |v k| ≤ 1
  · exact small.trans (le_max_right _ _)
  · have cmp := le_self_pow₀ (le_of_not_ge small) (by omega : 2*(l/(p-k.val)) ≠ 0)
    rw [pow_mul,sq_abs,← pow_mul] at cmp
    exact cmp.trans (term.trans (le_max_left _ _))

#print axioms ordinaryCenterScale_pow
#print axioms projected.ordinary_coefficient_bounds

end Hilbert16.CleanRoom.InductionCases
