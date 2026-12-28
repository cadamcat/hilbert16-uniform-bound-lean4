import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities2
/-!
# Retained join identities and bounds

Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem coupledFormula_atom_lifts_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (hlifts : E'.lift = E.lift) (sign : Bool) (j p : Fin m) (ell : Space m) :
    ∀ a ∈ (coupledFormula sign j p ell).atoms,
      (a.evaluation E).lift = (a.evaluation E').lift := by
  intro a ha
  rcases coupledFormula_atom_shape sign j p ell ha with hraw | ⟨i, hlog⟩
  · subst a
    change (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).lift =
      (E'.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).lift
    calc
      _ = E.lift sign j := E.raw_lift sign j (prefixCoefficients ell j)
      _ = E'.lift sign j := congrFun (congrFun hlifts.symm sign) j
      _ = _ := (E'.raw_lift sign j (prefixCoefficients ell j)).symm
  · subst a
    change (E.logarithm sign j i).lift = (E'.logarithm sign j i).lift
    calc
      _ = E.lift sign j := E.logarithm_lift sign j i
      _ = E'.lift sign j := congrFun (congrFun hlifts.symm sign) j
      _ = _ := (E'.logarithm_lift sign j i).symm

theorem piece_jet_eq_of_same_path {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (hpath : SamePacketPath T U) (hlifts : E'.lift = E.lift)
    (sign : Bool) (j p : Fin m) (ell : Space m)
    {DX DY : Set ℂ} (X : FormulaEvaluation E (coupledFormula sign j p ell) DX)
    (Y : FormulaEvaluation E' (coupledFormula sign j p ell) DY)
    {z : ℂ} (hzX : z ∈ DX) (hzY : z ∈ DY) :
    X.jet [] z = Y.jet [] z :=
  zero_jet_eq_of_lifts X Y hzX hzY
    (congrFun (same_path_input_eq hpath) z)
    (coupledFormula_atom_lifts_eq hlifts sign j p ell)
    (coupledFormula_hasNoDerivatives sign j p ell)

theorem determination_scale_eq_of_same_path {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (hpath : SamePacketPath T U) (hlifts : E'.lift = E.lift)
    (sign : Bool) (j l : Fin m) {z : ℂ}
    (hzT : z ∈ (T.geometry.room sign j).domain)
    (hzU : z ∈ (U.geometry.room sign j).domain) :
    (T.geometry.determination sign j).scale l z =
      (U.geometry.determination sign j).scale l z := by
  have hliftLog : (E.logarithm sign j l).lift = (E'.logarithm sign j l).lift := by
    calc
      _ = E.lift sign j := E.logarithm_lift sign j l
      _ = E'.lift sign j := congrFun (congrFun hlifts.symm sign) j
      _ = _ := (E'.logarithm_lift sign j l).symm
  have hjet := lifted_empty_jet_eq (E.logarithm sign j l) (E'.logarithm sign j l)
    hliftLog (same_path_input_eq hpath) hzT hzU
  change Complex.exp ((T.geometry.determination sign j).logarithm l z) =
    Complex.exp ((U.geometry.determination sign j).logarithm l z)
  rw [← E.logarithm_identity sign j l z hzT, hjet,
    E'.logarithm_identity sign j l z hzU]

theorem norm_prod_sub_prod_le (a b c d : ℂ) :
    ‖a * c - b * d‖ ≤ ‖a - b‖ * ‖c‖ + ‖b‖ * ‖c - d‖ := by
  have heq : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]

theorem determination_scale_re_nonneg {P_path : FreePath F}
    (geom : AngularGeometry P_path) (sign : Bool) (j l : Fin m) (hle : j ≤ l)
    {z : ℂ} (hz : z ∈ (geom.room sign j).domain) :
    0 ≤ ((geom.determination sign j).scale l z).re := by
  have hstart : (geom.room sign j).start < z.re := hz.1
  have href : 1 < P_path.referenceLog l z.re :=
    geom.reference_positive sign j l z.re hstart
  have hden : 0 < (1 + P_path.referenceLog l z.re) ^ geom.bufferPower := by positivity
  have hlow : 0 < P_path.scale l z.re /
      (1 + P_path.referenceLog l z.re) ^ geom.bufferPower :=
    div_pos (Real.exp_pos _) hden
  exact le_of_lt (lt_of_lt_of_le hlow (geom.retained_buffer sign j l z hle hz))

theorem coupled_formula_succ_level_jet {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j p : Fin m)
    (hp : p.val + 1 < m) (ell : Space m) (a : ℝ) (hjp : j ≤ p)
    {dom : Set ℂ} (hdom : dom ⊆ (T.geometry.room sign j).domain)
    (V_eval : FormulaEvaluation E
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a)) dom)
    {z : ℂ} (hz : z ∈ dom) :
    V_eval.jet [] z =
      ((E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
        Complex.exp (∑ l : Fin m,
          (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
            (T.geometry.determination sign j).scale l z)) *
        Complex.exp ((a : ℂ) * (T.geometry.determination sign j).scale p z) := by
  have hnil := coupled_formula_jet_nil E sign j ⟨p.val + 1, hp⟩
    (Function.update ell p a) V_eval hdom hz
  have hpref := prefixCoefficients_update_of_le ell p a j (Fin.le_iff_val_le_val.mp hjp)
  have hsplit := sum_level_succ_split sign j p hp ell a
    (Fin.le_iff_val_le_val.mp hjp) T.geometry z
  rw [hnil, hpref, hsplit, Complex.exp_add, ← mul_assoc]


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
