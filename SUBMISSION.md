# Palomar submission details

The proposed repository name is `knsv-counterexample`. Use this directory as
the root of a standalone public GitHub repository. Its metadata lists Jiaren
Lyu as author and responsible maintainer and identifies the MIT license.
If the result is published separately first, update the source entry to
identify that publication and its relationship to the proof here.

Before publication, run `./scripts/check-local.sh`. It builds the Lean
sources and replays the compared declarations through Comparator with Lean
and NanoDa. After publication, run the GitHub workflow below on the commit
you intend to submit.

The form at <https://submit.palomar-registry.org/> takes the following entries.

- **Repository** is the public GitHub owner and repository, for example
  `YOUR-ACCOUNT/knsv-counterexample`.
- **Commit** is the full 40-character SHA of the public commit that passed
  mechanical verification.
- **Comparator configuration** is `comparator.json`.
- **Project directory** and **Formalization metadata** can be blank when the
  Lake project is at the repository root as laid out here.
- **Existing Palomar ID** is blank for a first registration.
- **Your relationship to this formalization** is the declaration that applies
  to you. Supply approval evidence only with the relevant person's consent.
- **Notes** are optional. Suggested text follows.

> The target is Conjecture 8.1 of arXiv:2609.07728v2, restricted as stated there
> to simple graphs. The proof uses the finite-palette Tutte symmetric-function
> formulation and a two-color evaluation of the loopy polynomial at t = 1.
> The README gives the correspondence with the polynomials in the paper and
> describes the scope, provenance, and exact arithmetic.

The `Palomar mechanical preflight` GitHub Actions workflow uses Palomar's
full reusable verifier. Run it on the same commit and with the same
relationship you intend to submit. After a pass, authenticate through the
Palomar form, review the verification and editorial findings, and decide
whether to register.

See the [Palomar contribution guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
