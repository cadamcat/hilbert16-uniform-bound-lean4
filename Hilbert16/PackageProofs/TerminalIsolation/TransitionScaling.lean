import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
/-!
# The exact scaled finite transition identity

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem terminalScaledChildFactor {Z : ℂ} {a t : ℝ} :
    Complex.exp ((a : ℂ) * Z) * Complex.exp ((-(t : ℂ)) * Z) =
      Complex.exp (((a - t : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub : ((a - t : ℝ) : ℂ) = (a : ℂ) + -(t : ℂ) := by
    simp [sub_eq_add_neg]
  calc
    (a : ℂ) * Z + (-(t : ℂ)) * Z = ((a : ℂ) + -(t : ℂ)) * Z := by ring
    _ = ((a - t : ℝ) : ℂ) * Z := by rw [← hsub]

private theorem terminalList_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map fun z => c * z).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

theorem terminalFilter_ne_of_not_mem {a : ℝ} {l : List ℝ} (h : a ∉ l) :
    l.filter (· ≠ a) = l := by
  rw [List.filter_eq_self]
  intro c hc
  exact decide_eq_true (fun hca => h (hca ▸ hc))

private theorem terminalFilter_cons_ne {a t : ℝ} {ts : List ℝ} (ht : t ≠ a) :
    (t :: ts).filter (· ≠ a) = t :: ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

private theorem terminalFilter_cons_eq {a : ℝ} {ts : List ℝ} :
    (a :: ts).filter (· ≠ a) = ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_false (fun h => h rfl)]
  rfl

private theorem terminalSum_selected_split (f : ℝ → ℂ) (a : ℝ) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) :
    (terms.map f).sum = f a + ((terms.filter (· ≠ a)).map f).sum := by
  induction terms with
  | nil => cases ha
  | cons t ts ih =>
      have hcons := List.nodup_cons.mp hnd
      by_cases ht : t = a
      · have hnot : a ∉ ts := fun ha' => hcons.1 (ht ▸ ha')
        rw [List.map_cons, List.sum_cons, show t = a from ht,
          terminalFilter_cons_eq, terminalFilter_ne_of_not_mem hnot]
      · have ha' : a ∈ ts := by
          rcases List.mem_cons.mp ha with h | h
          · exact absurd h.symm ht
          · exact h
        rw [List.map_cons, List.sum_cons, terminalFilter_cons_ne ht,
          List.map_cons, List.sum_cons, ih hcons.2 ha']
        ring

theorem terminalIsolation_scaled_transition_identity
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (vS vU : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (terms : List ℝ) (hnd : terms.Nodup)
    (x : ComplexSpace (n + k)) (coord : ℂ)
    (hlogS : Complex.exp (vS (.logarithm sign p p) x) = coord)
    (hlogU : ∀ t ∈ terms, Complex.exp (vU (.logarithm sign p p) x) = coord)
    (hprefix : vS (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x =
      vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x)
    (hselected : a ∈ terms →
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x =
        vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x)
    (hselectedZero : a ∉ terms →
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x = 0) :
    (childIsolationFormula C sign p ell a).eval vS x =
      Complex.exp ((a : ℂ) * coord) *
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU x +
        ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
          Complex.exp (((a - t : ℝ) : ℂ) * coord) *
            vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
  rw [terminalFormula_eval, terminalTransition_eval]
  set prefixU := vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x
  set rawS := vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x
  set rawU := fun t : ℝ =>
    vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  set E := Complex.exp ((a : ℂ) * coord)
  have hsumNeg : (terms.map fun (t : ℝ) =>
      Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) * rawU t).sum =
      (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum := by
    apply terminalReadListSum
    intro t ht
    rw [hlogU t ht]
  have hscaled : E * (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum =
      (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by
    rw [terminalList_mul_sum]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    rw [← mul_assoc, terminalScaledChildFactor]
  have hcancel : (terms.map fun (t : ℝ) =>
      Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum - rawS =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by
    by_cases ha : a ∈ terms
    · have hsplit := terminalSum_selected_split
        (fun t => Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t) a terms hnd ha
      have hfactor : Complex.exp (((a - a : ℝ) : ℂ) * coord) * rawU a = rawU a := by
        have hzero : ((a - a : ℝ) : ℂ) = 0 := by simp
        rw [hzero, zero_mul, Complex.exp_zero, one_mul]
      rw [hsplit, hfactor, hselected ha]
      ring
    · rw [hselectedZero ha, terminalFilter_ne_of_not_mem ha, sub_zero]
  rw [hlogS, hprefix]
  calc
    E * prefixU - rawS =
        E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum) +
          (E * (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum -
            rawS) := by ring
    _ = E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum) +
          ((terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum -
            rawS) := by rw [hscaled]
    _ = E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum) +
          ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
            Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by rw [hcancel]
    _ = E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) *
            Complex.exp (vU (.logarithm sign p p) x)) * rawU t).sum) +
          ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
            Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by rw [hsumNeg]

end Hilbert16.PackageProofs.TerminalIsolation
