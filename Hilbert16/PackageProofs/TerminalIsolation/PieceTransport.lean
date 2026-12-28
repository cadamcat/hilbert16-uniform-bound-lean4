import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.RootTargets.RootEvaluation
/-!
# Exact piece values across retained paths and lifts

Local representatives on the same lifted branch agree at a common input.
The original coupled formula therefore has the same empty jet on both states.
Source: 03-separation.tex:91–112,270–294,1118–1150.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Two evaluations of one undifferentiated formula with the same atom lifts
and the same input value have the same undifferentiated jet at a common
point of their domains. -/
theorem smoothPiece_zero_jet_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    {f : PacketFormula C} {X Y : Set ℂ}
    (A : FormulaEvaluation E f X) (B : FormulaEvaluation E' f Y)
    {z : ℂ} (hzX : z ∈ X) (hzY : z ∈ Y)
    (hinput : T.input z = U.input z)
    (hlift : ∀ a ∈ f.atoms, (a.evaluation E).lift = (a.evaluation E').lift)
    (hnd : SmoothPiece f) : A.jet [] z = B.jet [] z := by
  obtain ⟨W, v, _, hxW, hrepresentatives, _, hjet⟩ := A.local_formula z hzX
  obtain ⟨W', w, _, hxW', hrepresentatives', _, hjet'⟩ := B.local_formula z hzY
  have hvalues : ∀ a ∈ f.atoms, v a (T.input z) = w a (T.input z) := by
    intro a ha
    obtain ⟨r, htag, hdomain, heq⟩ := hrepresentatives a ha
    obtain ⟨s, htag', hdomain', heq'⟩ := hrepresentatives' a ha
    have htagEq : a.function.tag r = a.function.tag s := by
      calc
        a.function.tag r = (a.evaluation E).lift := htag
        _ = (a.evaluation E').lift := hlift a ha
        _ = a.function.tag s := htag'.symm
    have hxW'common : T.input z ∈ W' := by rw [hinput]; exact hxW'
    calc
      v a (T.input z) = a.function.value r (T.input z) := heq hxW
      _ = a.function.value s (T.input z) :=
        a.function.overlap r s htagEq ⟨hdomain hxW, hdomain' hxW'common⟩
      _ = w a (T.input z) := (heq' hxW'common).symm
  have hjetA : A.jet [] z = f.eval v (T.input z) := by
    simpa only [complexIndependentJet] using hjet []
  have hjetB : B.jet [] z = f.eval w (U.input z) := by
    simpa only [complexIndependentJet] using hjet' []
  rw [hjetA, hjetB, ← hinput]
  exact smoothPiece_eval_congr v w f hnd (T.input z) hvalues

/-- The atoms of a band's coupled formula are lifted at the band's own lift,
so two states with the same lifts evaluate them at the same branches. -/
theorem coupledFormula_atom_lifts_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (hlifts : E'.lift = E.lift) (sign : Bool) (j p : Fin m) (ell : Space m) :
    ∀ a ∈ (coupledFormula sign j p ell).atoms,
      (a.evaluation E).lift = (a.evaluation E').lift := by
  intro a ha
  rcases Hilbert16.RootTargets.mem_coupledFormula_atoms sign j p ell ha with hraw | ⟨i, hlog⟩
  · subst a
    change (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).lift =
      (E'.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).lift
    calc
      _ = E.lift sign j := E.raw_lift sign j (prefixCoefficients ell j)
      _ = E'.lift sign j := (congrFun (congrFun hlifts.symm sign) j)
      _ = _ := (E'.raw_lift sign j (prefixCoefficients ell j)).symm
  · subst a
    change (E.logarithm sign j i).lift = (E'.logarithm sign j i).lift
    calc
      _ = E.lift sign j := E.logarithm_lift sign j i
      _ = E'.lift sign j := (congrFun (congrFun hlifts.symm sign) j)
      _ = _ := (E'.logarithm_lift sign j i).symm

/-- The transfer of a coupled piece between two states of the same path with
the same lifts: at every common point of the two band rooms the
undifferentiated jets of the two piece evaluations agree. -/
theorem samePath_piece_jet_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (hpath : SamePacketPath T U) (hlifts : E'.lift = E.lift)
    (sign : Bool) (j p : Fin m) (ell : Space m)
    {S S' : Set ℂ}
    (X : FormulaEvaluation E (coupledFormula sign j p ell) S)
    (Y : FormulaEvaluation E' (coupledFormula sign j p ell) S')
    {z : ℂ} (hzX : z ∈ S) (hzY : z ∈ S') :
    X.jet [] z = Y.jet [] z :=
  smoothPiece_zero_jet_eq X Y hzX hzY (congrFun (Hilbert16.PackageProofs.ChildUpgradeTransport.samePacketPath_input_eq T U hpath) z)
    (coupledFormula_atom_lifts_eq hlifts sign j p ell)
    (smoothPiece_coupledFormula sign j p ell)

end Hilbert16.PackageProofs.TerminalIsolation
