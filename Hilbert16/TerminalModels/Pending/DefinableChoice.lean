import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalModels.Pending.DefinableChoiceLast
/-! # Definable choice of a parameter-only tuple -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set
open Hilbert16.Preparation (Space GloballySubanalytic GloballySubanalyticOn)

/- Proof sketch. Induction on `m`; `Space (n + (m + 1))` is `Space ((n + m) + 1)`
definitionally. For `m = 0` take `σ p := Fin.elim0`-tuple, since
`Fin.append p y` does not depend on `y : Space 0`. For `m + 1`: let
`U := {q : Space (n + m) | ∃ t, Fin.snoc q t ∈ T}` (projection constructor) and
get `σ'` for `U` by induction. Let `T' := {w : Space (n + 1) |
Fin.snoc (Fin.append (Fin.init w) (σ' (Fin.init w))) (w (Fin.last n)) ∈ T}`;
it is definable by `globallySubanalytic_tuple_preimage` (base `univ`, the
coordinates of `w` and of `σ' (Fin.init w)` as definable functions, via
`GloballySubanalyticOn.comp_init`/`coordinate`). Take `t` from
`exists_definable_choice_last` for `T'`, and `σ p := Fin.snoc (σ' p) (t p)`.
If `Fin.append p y ∈ T`, then `Fin.append p (Fin.init y) ∈ U`, so
`Fin.append p (σ' p) ∈ U`, so `Fin.snoc p t₀ ∈ T'` for some `t₀`, so
`Fin.snoc p (t p) ∈ T'`; conclude with `Fin.append p (Fin.snoc v t) =
Fin.snoc (Fin.append p v) t` (`Fin.append_snoc`, or `funext` and
`Fin.lastCases`/`Fin.addCases`). -/
theorem exists_definable_choice {n m : ℕ} {T : Set (Space (n + m))}
    (hT : GloballySubanalytic T) :
    ∃ σ : Space n → Space m, (∀ i, GloballySubanalyticOn univ (fun p => σ p i)) ∧
      ∀ (p : Space n) (y : Space m), Fin.append p y ∈ T → Fin.append p (σ p) ∈ T := by
  induction m with
  | zero =>
      refine ⟨fun _ => Fin.elim0, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro p y hy
        simpa only [Fin.append_right_nil p y rfl,
          Fin.append_right_nil p (Fin.elim0) rfl] using hy
  | succ m ih =>
      let U : Set (Space (n + m)) := {q | ∃ t : ℝ, Fin.snoc q t ∈ T}
      have hU : GloballySubanalytic U := by
        exact hT.projection
      obtain ⟨σ', hσ', hσ'prop⟩ := ih hU

      let Gcoord : Fin m → Set (Space (n + m)) := fun j =>
        {q | q (Fin.natAdd n j) = σ' (fun i => q (Fin.castAdd m i)) j}
      let G : Set (Space (n + m)) := {q | ∀ j, q ∈ Gcoord j}
      have hGcoord (j : Fin m) : GloballySubanalytic (Gcoord j) := by
        let ψ : Fin (n + 1) → MvPolynomial (Fin (n + m)) ℝ :=
          Fin.snoc (fun i => MvPolynomial.X (Fin.castAdd m i))
            (MvPolynomial.X (Fin.natAdd n j))
        have hgraph := hσ' j
        change GloballySubanalytic
          {z : Space (n + 1) | Fin.init z ∈ univ ∧
            z (Fin.last n) = σ' (Fin.init z) j} at hgraph
        have h := hgraph.polynomialPreimage ψ
        have heval (q : Space (n + m)) :
            (fun i => MvPolynomial.eval q (ψ i)) =
              Fin.snoc (fun i => q (Fin.castAdd m i)) (q (Fin.natAdd n j)) := by
          funext i
          exact Fin.lastCases (by simp [ψ]) (fun k => by simp [ψ]) i
        simpa only [Gcoord, heval, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last,
          mem_univ, true_and] using h
      have hG : GloballySubanalytic G := by
        have h := Hilbert16.ScalarSubdivision.globallySubanalytic_forall_fin
          Gcoord hGcoord
        exact h

      let Tsel : Set (Space ((n + m) + 1)) :=
        {z | Fin.init z ∈ G ∧ z ∈ T}
      have hGcyl : GloballySubanalytic {z : Space ((n + m) + 1) | Fin.init z ∈ G} := by
        simpa only [MvPolynomial.eval_X, Fin.init_def, mem_setOf_eq] using
          hG.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
      have hTsel : GloballySubanalytic Tsel := by
        exact hGcyl.inter hT
      obtain ⟨t, ht, htprop⟩ :=
        exists_definable_choice_last (n := n + m) (T := Tsel) hTsel

      have hcoords : ∀ i : Fin (n + m),
          GloballySubanalyticOn univ (fun p => Fin.append p (σ' p) i) := by
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left] using
            (GloballySubanalyticOn.coordinate
              (GloballySubanalytic.univ : GloballySubanalytic (univ : Set (Space n))) j)
        · simpa only [Fin.append_right] using hσ' j
      have hlast : GloballySubanalyticOn univ
          (fun p => t (fun j => Fin.append p (σ' p) j)) := by
        have hcomp := Hilbert16.ScalarSubdivision.globallySubanalyticOn_comp_tuple
          (GloballySubanalytic.univ : GloballySubanalytic (univ : Set (Space n)))
          (fun i p => Fin.append p (σ' p) i) hcoords
          (C := univ) ht
        have hdomain :
            {p : Space n | p ∈ (univ : Set (Space n)) ∧
              (fun i => Fin.append p (σ' p) i) ∈ (univ : Set (Space (n + m)))} =
                (univ : Set (Space n)) := by
          ext p
          simp
        rw [hdomain] at hcomp
        exact hcomp

      refine ⟨fun p => Fin.snoc (σ' p) (t (fun j => Fin.append p (σ' p) j)), ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hlast
        · simpa only [Fin.snoc_castSucc] using hσ' j
      · intro p y hy
        let q : Space (n + m) := Fin.append p (σ' p)
        have hyU : Fin.append p (Fin.init y) ∈ U := by
          refine ⟨y (Fin.last m), ?_⟩
          simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hy
        have hqU : Fin.append p (σ' p) ∈ U := hσ'prop p (Fin.init y) hyU
        obtain ⟨t₀, ht₀⟩ := hqU
        have hqG : q ∈ G := by
          change ∀ j, q ∈ Gcoord j
          intro j
          change q (Fin.natAdd n j) = σ' (fun i => q (Fin.castAdd m i)) j
          simp [q]
        have hsource : Fin.snoc q t₀ ∈ Tsel := by
          simp only [Tsel, mem_setOf_eq, Fin.init_snoc]
          exact ⟨hqG, ht₀⟩
        have htarget := htprop q t₀ hsource
        have htargetT : Fin.snoc q (t q) ∈ T := htarget.2
        have hfinal :
            Fin.append p
                (Fin.snoc (σ' p) (t (fun j => Fin.append p (σ' p) j))) =
              Fin.snoc q (t q) := by
          rw [Fin.append_snoc]
        change Fin.append p
            (Fin.snoc (σ' p) (t (fun j => Fin.append p (σ' p) j))) ∈ T
        rw [hfinal]
        exact htargetT

end Hilbert16.TerminalModels
