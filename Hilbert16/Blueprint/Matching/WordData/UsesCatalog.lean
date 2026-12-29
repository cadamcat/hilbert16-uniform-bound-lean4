import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas

/-!
# `OpenWordAtlas.UsesCatalog`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The atlas uses literal letters from the supplied catalog, only its
selected geometric words, and exactly its original exceptional orbits.
Source: 11-counting.tex:249–434. -/
def OpenWordAtlas.UsesCatalog {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (W : OpenWordAtlas d) (T : GeometricTemplates S)
    (C : TerminalCatalog T) : Prop :=
  W.exceptionBound = T.exceptionBound ∧ W.exceptions = T.exceptions ∧
    ∀ j, ∃ symbol : Fin (W.word j).links → Fin C.count,
      (∀ edge, (W.word j).letter edge = C.letter (symbol edge)) ∧
      List.ofFn (fun edge => C.geometric (symbol edge)) ∈ T.words
