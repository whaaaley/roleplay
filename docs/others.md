# What there is already

Looked up on December 31, 2026, with a few searches. We found no language that does all of it, which doesn't prove that there is none. Each part has been done before. What the last column says is how we understand the pages linked here, not a full study.

| What | What it shares with ours | What it lacks |
| --- | --- | --- |
| [STORM](https://ranjitjhala.github.io/static/storm-osdi21.pdf), 2021 | Permissions beside the tables, checked when compiling. The core of the method is proven | The program itself is ordinary Haskell |
| Ur/Web with UrFlow, 2010, described in the STORM paper | A language for web apps, with permissions checked when compiling | Permissions are written as SQL queries |
| [Laconic/Web](http://adam.chlipala.net/papers/LaconicTR/LaconicTR.pdf), 2006 | Where Ur/Web comes from. Types that say enough about a web app to leave out its boilerplate | Its report is about types and generated code. We only read about it in short |
| [Wasp](https://wasp.sh/docs) | An app described on a higher level, with the glue to React, Node and Prisma made from it. It [began with a language of its own](https://blog.logrocket.com/leveraging-wasp-full-stack-development/) and now [describes the app in TypeScript](https://wasp.sh/blog/2026/06/15/wasp-typescript-spec) | What a query or an action does is ordinary TypeScript. We saw no proof |

## Permissions and contracts

| What | What it shares with ours | What it lacks |
| --- | --- | --- |
| [ZenStack](https://zenstack.dev/blog/model-authz) | Permissions on the table, in the schema of Prisma | Put into each query while the app runs. We saw no proof |
| [Gel](https://docs.geldata.com/reference/datamodel/access_policies) | Permissions on the type, for each action | A database that checks them on each query. We saw no proof |
| [Daml](https://docs.canton.network/overview/reference/ledger-model/structure) | Who may do what stands in the program, all or nothing, [tests](https://docs.canton.network/sdks-tools/cli-tools/daml-script) with several people | Made for contracts on a shared ledger, checked while it runs |
| [Dafny](https://dafny.org/latest/DafnyRef/DafnyRef) | [`modifies`](https://dafny.org/latest/DafnyRef/DafnyRef#sec-modifies-clause) names what a method may change, and that is proven. It is about objects in memory, where our `only` is about rows, how many are added, and what goes with them | A language for programs in general. Tables, people and permissions would have to be written in it first |
| [Liquid Haskell](https://ucsd-progsys.github.io/liquidhaskell/) | Refinement types: a type with a condition that is checked when compiling, as [our limits](functions.md#limits-are-part-of-the-type) are | Conditions of many kinds, which a solver decides. Ours are limits alone, so no solver is needed |

STORM is the closest and should be read in full before a compiler is built: in its three case studies it needed one line of type annotation for every 19 lines of code, and under 1% of an app had to be trusted.

Not looked at: whether STORM or UrFlow are still looked after, and whether something is used inside a company without being public.
