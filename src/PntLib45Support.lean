-- Adapted from PrimeNumberTheoremAnd by its contributors (Apache-2.0).
-- https://raw.githubusercontent.com/AlexKontorovich/PrimeNumberTheoremAnd/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
-- Imports renamed, blueprint annotations and unrelated sections omitted.
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
