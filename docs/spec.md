# Specification

One line for each rule of roleplay, with its reason. The other docs explain. Where one of them says something else, this page is right.

Every line has a state:

- **built:** it works, and has tests.
- **proposed:** the docs describe it, and it isn't built, or only in part.
- **open:** it may still change. It has no reason yet, one word means two things, or its name or place in the language is still being decided.

A reason is never made up afterwards. Where none was written down, the line says "None found". A link leads to where the reason comes from. One without a link was given when the rule was decided.

## The language as a whole

| Rule | Reason | State |
| --- | --- | --- |
| A program says what an app means, and never which tool does the work, but for its `use` lines | An app should outlive the tools it runs on. [Backend](backend.md#what-it-is-for) | built |
| What only other code needs stays out of the language | Small is what makes it easy to verify. [Backend](backend.md#what-it-is-for) | built |
| Of two ways that are equal otherwise, the one that is easier to prove wins | A program should be easy to verify formally. [Backend](backend.md#what-it-is-for) | built |
| When that is equal too, the one that looks more like TypeScript wins | What is familiar is easy to read | built |
| A word gets in when three real procedures need it, but for the basics of numbers, texts and lists | It keeps the language small, and the basics belong to programming. [Dictionary](dictionary.md) | built |
| `every` and `copyFiles` are in with one procedure each | Nothing else can do what they do. [Dictionary](dictionary.md) | built |
| Every program ends | In a language where one can run forever, no tool can tell for each program whether it does. [Functions](functions.md#what-it-cant-see) | built |
| There is no configuration file | Rules in a configuration were harder to read, and stood in two places | built |
| One engine runs each program as data | A change to an app needs no new proof of its WebAssembly. [Structure](structure.md#other-ways-to-run-a-program) | proposed |

## How it is written

| Rule | Reason | State |
| --- | --- | --- |
| A name or word has no space in it | What belongs together is seen together, also without colors | built |
| What compares or combines is a symbol | A condition can be read without colors. [Dictionary](dictionary.md#symbols) | built |
| Blocks go by indentation | Braces hold names only, so a block and a set of fields can't be mixed up | built |
| A tab doesn't compile in front of a line or between its words, and can stand in a text in quotes and in a comment | None found | open |
| Curly braces hold names and fields, and never a step | `where` in parentheses would look like a function call | built |
| A line that begins with a word and a colon describes, and never does anything | The form of a line tells what kind it is, to a person and to the reader | built |
| Two or more promises under `only:` stand one on each line | The same program always looks the same. [Backend](backend.md#promises-and-steps) | built |
| Tables and enums begin with a capital | `team: Team.id` shows which is the value and which the table. [Backend](backend.md#names-and-symbols) | built |
| `Nothing` and the answers begin with a capital | The language brings them, and that is seen | built |

### Order and names

| Rule | Reason | State |
| --- | --- | --- |
| Mixing `&&` and `\|\|` needs parentheses | None found | open |
| A `+` beside `where`, `limit`, `with` or `pick` needs parentheses | `a + b limit 3` is easy to misread. [Functions](functions.md#numbers) | built |
| `with` always names the field and its value, never `{ title }` alone | One always sees what is set. [Backend](backend.md#copies-and-rows) | built |
| What stands in a file can have any order | A table can point to one further down. [Structure](structure.md#files-and-the-tool-for-each-word) | built |
| A name can't be a word of the language, but for a field and a parameter | The place tells which one is meant. [Dictionary](dictionary.md) | built |
| A name can't get a new value | None found | open |
| An `if` in a procedure or function ends in a return, and there is no else | None found | open |

## Types

| Rule | Reason | State |
| --- | --- | --- |
| A type is written only where something new comes in | All else can be worked out. [Backend](backend.md#types) | built |
| A number and a text have a smallest and a largest | How long a title should be, nobody but the author knows. [Backend](backend.md#what-can-be-worked-out) | built |
| A condition in a type is a limit and nothing else | No solver is needed, so the answer is always the same and comes at once. [Functions](functions.md#what-the-condition-can-be) | built |
| A number lies within 9007199254740991 of zero | JavaScript holds each whole number exactly up to there. [Dictionary](dictionary.md#types-and-answers) | built |
| All numbers are whole | None found | open |
| A text has no character U+0000 | Postgres can't store it. [Dictionary](dictionary.md#what-a-text-is) | built |
| Spaces at both ends of a text are cut off as it comes in | None found | open |
| There is no null and no any, no class, no throw | There is little to work out then, so no type is guessed. [Backend](backend.md#types) | built |
| A comparison with `Nothing` is the whole condition of an `if`, an `every` or an `expect` | One line alone tells what is ruled out. [Backend](backend.md#nothing-and-fields-that-are-unique) | built |
| In a role it can stand behind `&&` | There it only asks whether a row is there. [Backend](backend.md#nothing-and-fields-that-are-unique) | built |
| In an `always` it can stand before `\|\|`, as in `taken == Nothing \|\| taken <= seats` | An `always` has no `if` that could rule it out. [Tests](tests.md#what-always-can-say) | built |

## Who may do what

| Rule | Reason | State |
| --- | --- | --- |
| Rights stand on the table and nowhere else | Nothing is repeated in each procedure, and none can forget it. [README](../README.md#background) | built |
| What no right allows, nobody may do | In most languages each place that reads or writes has to remember the rules, and one that forgets lets somebody in. [README](../README.md#background) | built |
| For a row that the caller may not read, `read` gives `Nothing`, `list` leaves it out and `count` doesn't count it | A procedure can't tell it from a row that isn't there, so it can't give it away. [Backend](backend.md#which-fields) | built |
| When only a row opened inside another can't be read, that part is `Nothing` and the row around it stays | The opened row is asked for by itself. [Backend](backend.md#rows-opened-and-pages) | built |
| `attach` is a right of its own | Whoever can point a share at a bookmark can give it away. [Backend](backend.md#the-rights) | built |
| A right can name the value a field may get | Else whoever may turn an editor into a reader could do the opposite too. [Backend](backend.md#which-value) | built |
| A right can't say from which value | None found | open |
| `add` is asked for the whole row, and two lines are never mixed | Somebody with both rights could else add a row that neither allows. [Backend](backend.md#how-it-is-asked) | built |
| A role finds only rows that were stored before the write | Nobody can let themselves in with the write that needs it. [Backend](backend.md#the-rights) | built |
| No role uses another | Looking one up always ends. [Backend](backend.md#roles) | built |

### Reading and asking

| Rule | Reason | State |
| --- | --- | --- |
| In a procedure the fields in a `where` need the right to read them | Nobody can find out a field by searching for it. [Backend](backend.md#which-fields) | built |
| A field of a secret or a user that has the name of a caller can't be named in a right | Nothing would say which of the two has it | built |
| A secret in the `where` of a `read` needs no such right | Who sends it has it already. [Backend](backend.md#which-fields) | built |
| In a procedure `read` and `list` name their fields with `pick` | The line shows all it asks for, and nothing further down changes that. [Backend](backend.md#which-fields) | built |
| In a test they can do without, and give whole rows | A test asks for no right, and rows can be compared whole. [Tests](tests.md#looking-at-the-rows) | built |
| Only a procedure that touches no table has a `who` | All others follow the tables. Two places for rights would be one too many | built |
| A caller check gives yes or no, and refuses nothing by itself | A public link still works for somebody whose login has run out. [Backend](backend.md#callers) | built |
| A test does its own reading and saving without rights | Nobody of the app does it: it sets up and looks. [Tests](tests.md#what-a-test-may-do-that-a-procedure-cant) | built |

## What a procedure does

| Rule | Reason | State |
| --- | --- | --- |
| Its writes stand one right behind the other, and all of them happen or none | The plan is ready before the database gets it, and rights are asked for that plan. [Backend](backend.md#writes) | built |
| After the write nothing stands that can fail | An answer about it is then true. [Backend](backend.md#the-shape-of-a-procedure) | built |
| A `read` finds its row by `id` or by all fields of one `unique`, each with one value | So it is one row at most. [Backend](backend.md#nothing-and-fields-that-are-unique) | built |
| A field in a `unique` can't be `optional` | So the fields of a `unique` always find one row at most. [Backend](backend.md#nothing-and-fields-that-are-unique) | built |
| A row that is changed comes from a `read`, not from a list | A list may be old. [Backend](backend.md#writes) | built |
| A write happens only if what was read still holds | Nothing it was decided on may have changed meanwhile. [Backend](backend.md#two-at-once) | built |
| `only:` names all a procedure may write | A type can't say it, and nobody but the author knows. [Backend](backend.md#what-can-be-worked-out) | built |
| A whole row never goes out | What goes out is seen at the place where it goes out | built |
| Every procedure has one `fails` text | Who wants two messages has two procedures | built |
| A `return` stands once at the end of a way | In languages people know it ends the procedure, so a second one would seem never to run | built |
| A procedure asks no other one | None found | open |
| No procedure writes a line to the log | Each request is logged by itself, and that is glue | proposed |
| No procedure keeps a value for a while | The tool that reads can do that, and the program means the same without it | proposed |

### Requests, and what screens hear

| Rule | Reason | State |
| --- | --- | --- |
| A request has a number that comes again when it is tried again | Trying again is safe, and nothing is written twice. [Backend](backend.md#the-request-number) | built |
| `atMost` counts the requests of one person to one procedure that were stored in the last minute, hour or day | Their numbers are stored with the writes anyway, so nothing new is kept. [Backend](backend.md#what-counts) | built |
| A request counts once it is stored, also when its `saveOnce` found the row there | The write went through, whatever it changed. [Backend](backend.md#what-counts) | built |
| Somebody signed in counts as that user, also when they bring a secret | It is the same person, however they came in. [Backend](backend.md#who-it-counts-and-while-two-versions-run) | built |
| Somebody without an account counts by the row their secret opens | Nothing else tells them from anybody else. [Backend](backend.md#who-it-counts-and-while-two-versions-run) | built |
| A procedure with `atMost` doesn't compile when it lets somebody write who has neither an account nor a secret | They can't be told from anybody else. [Backend](backend.md#who-it-counts-and-while-two-versions-run) | built |
| Nor when somebody without an account could bring two secrets | Nothing says which of the two rows would count. [Backend](backend.md#who-it-counts-and-while-two-versions-run) | built |
| `atMost` is not for reading | That is up to a check such as `tokenLimit`. [Backend](backend.md#going-back-and-several-procedures) | built |
| A note tells the screens that something changed, and never what | Each asks again with the rights of that moment. [Backend](backend.md#screens-hear-of-changes) | proposed |
| A stream is its procedure, run again | It can't show what the procedure wouldn't give. [Backend](backend.md#who-gets-it) | proposed |
| A function by hand and a query say what they give | The language can't look inside. [Backend](backend.md#types) | proposed |

### Pipelines

| Rule | Reason | State |
| --- | --- | --- |
| What stands between two calls or waits is one stretch, and its writes all happen or none | So what is proven for a procedure holds for it. [Pipelines](pipeline.md#stretches) | proposed |
| A stretch saves only rows that it has read itself | A row can change while a call or a wait takes its time. [Pipelines](pipeline.md#stretches) | proposed |
| A pipeline can call another one as a part of itself | Branches meet again behind the call, and a return in the part passes over one item. [Pipelines](pipeline.md#parts) | proposed |
| A failed call ends the pipeline, unless `optional` stands in front | Going on is a decision, and the word means the same in a table. [Pipelines](pipeline.md#going-on-after-a-failure) | proposed |
| No for good is an answer and no failure | An answer isn't asked for again. [Pipelines](pipeline.md#asking-something-outside) | proposed |
| The tool says how often a failure is tried again, and the program doesn't | It is up to the service, and nobody has to think about it. [Pipelines](pipeline.md#asking-something-outside) | proposed |
| `list` can stand in a pipeline, with a limit, and what it gave is remembered | After a crash the loop goes over the same items. [Pipelines](pipeline.md#loops-and-lists) | proposed |
| Each pass of a loop has steps of its own, one item after the other | After a crash only what is missing gets done. [Pipelines](pipeline.md#loops-and-lists) | proposed |
| A `wait` for a row has a limit | So every pipeline ends. [Pipelines](pipeline.md#waiting) | proposed |
| Answers are deleted when the run is done, or 30 days after it stopped | They can hold what people wrote. [Pipelines](pipeline.md#what-is-remembered) | proposed |
| A run keeps the steps it began with, and takes the new tables and rights | Its place in the program stays true, and a right that was taken away is gone. [Pipelines](pipeline.md#when-the-program-changes) | proposed |

## Files

| Rule | Reason | State |
| --- | --- | --- |
| `save`, `saveOnce` and `remove` stand only in the file with the table they write to | One file shows each procedure that writes to a table, and its tests. [Domain](domain.md#queries-functions-and-the-rows-of-a-test) | built |
| Removing a row also removes its parts and empties `optional` fields in tables of other files | What a table says about rows that point to it holds across files. [Domain](domain.md#what-the-compiler-insists-on) | built |
| Tests stand in the file of what they test | A file is a whole slice of the app, from its roles to its tests | built |
| A procedure can't be taken from another file | Each is a route, and what two share is a function. [Domain](domain.md#what-can-be-taken) | built |
| What isn't taken can't be named, and what isn't used can't be taken | The top of a file shows what it names from others. [Domain](domain.md#what-comes-along-and-other-names) | built |
| A table and a procedure have a name nobody else has in the program | One is the name in the database, the other the route. [Domain](domain.md#names-that-are-free) | built |
| A program ends in `.rp` | File endings should be short, and no language on GitHub has this one | built |

## Tests

| Rule | Reason | State |
| --- | --- | --- |
| A test is written in the words of a procedure | Two languages would be one too many. [Tests](tests.md#how-they-are-used) | built |
| A change that no `expect` notices makes a test fail | A surprise can't slip through. [Tests](tests.md#what-isnt-looked-at-cant-change) | built |
| Each name in a line under `can` that a procedure uses needs a test where it says yes | A proof can't show that the rules are the ones we meant. [Tests](tests.md#what-is-needed) | built |
| Each question a place asks for a right needs a test where nobody says yes | A proof can't show that the rules are the ones we meant. [Tests](tests.md#what-is-needed) | built |
| Changing a field asks two of them, about the row as it was and as it will be | An owner who gives the row away is a no to the second, and a stranger to the first. [Tests](tests.md#what-is-needed) | built |
| A case that can't happen needs no test, and a person lists those the checker can't see | No test could ever reach it. [Tests](tests.md#what-cant-happen) | built |
| The clock stands still, and ids are counted | The test comes out the same on each run. [Tests](tests.md#time-and-tools) | built |
| A test about every case is tried with 500 made-up ones, and proven from the same lines where the proof can do it yet | Nobody writes the same thing twice, or a proof beside the program. [Proof](proof.md#tests-about-every-case-proven) | built |
| `roleplay test` says how many cases were tried and how many reached an `expect`, and `scripts/proven` says which tests are proven | Having tried it is not the same. [Tests](tests.md#what-the-compiler-says) | built |
| A test counts as proven when Lean proves it, and `roleplay test` passes it with each `expect` reached | One that never looks at anything is always true. [Tests](tests.md#what-the-compiler-says) | built |
| An `if` in a test with its own rows has to hold | Nothing below it is left out without a word. [Tests](tests.md#what-a-test-may-do-that-a-procedure-cant) | built |
| `always` is about one row | Two requests at once could break a rule about several. [Tests](tests.md#what-always-can-say) | built |

## The words

Each word has one meaning. A word that can stand in several blocks means the same in all of them. Six still mean two things and have two lines here, marked as open.

### What a file is made of

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `table` | What is stored, and who may do what with it | file | Databases call it that, so it is known | built |
| `procedure` | What somebody can ask for | file | tRPC calls it that, so it is known | built |
| `function` | A calculation that touches nothing outside | file | What two procedures share is a function. [Domain](domain.md#what-can-be-taken) | built |
| `test` | An example, or a statement about every case, that has to come out | file | It fits the words there were already. Given, when and then would add more | built |
| `role` | Who has a role for a row | file | Who it is depends on the row, so it is looked up. [Teams](teams.md#the-tables) | built |
| `caller` | Checks on who asks, which all have to hold | file | It is a fact about who asks, whatever the row. [Backend](backend.md#who-may-do-what) | built |
| `enum` | The values something can have | file | TypeScript calls it that, so it is known | built |
| `use` | Which tool does the work of some words | file | To swap a tool, one line changes. [Backend](backend.md#which-tool-does-the-work) | built |
| `query` | A search written by hand, which can't write | file | Searches over many tables are no part of the language. [Backend](backend.md#what-it-cant-do) | proposed |

### Words with two meanings

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `for` | Does its block once for each item | procedure | TypeScript has it, so it is known | open |
| `for` | Which words a tool does the work of | file | None found | open |
| `each` | A list with one result for each item | procedure, function, test | It belongs to the basics of programming. [Dictionary](dictionary.md#numbers-texts-and-lists) | open |
| `each` | Stands between a number and a stretch of time | procedure | None found | open |
| `from` | The file that something is taken from | file | The two words of a role do it, so none is added. [Domain](domain.md#what-can-be-taken) | open |
| `from` | The table a role looks in | role | None found | open |
| `take` | The names taken from a file | file | The two words of a role do it, so none is added. [Domain](domain.md#what-can-be-taken) | open |
| `take` | The field that holds the people | role | None found | open |

#### Two more of them

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `given` | Any row or value of a type, so a test is about every case | test | A proof can start from the same lines, so nothing is written twice. [Proof](proof.md#tests-about-every-case-proven) | open |
| `given` | Sets what no row can say, such as the time | test | The rest of a test is rows, and these things are none. [Tests](tests.md#time-and-tools) | open |
| `to` | Stands between the smallest and the largest | table, procedure, function, test, query | None found | open |
| `to` | The value a right allows for a field | table | Without a value, a right to lower a role would be one to raise it. [Backend](backend.md#which-value) | open |

### In a table

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `can` | Each right, and who has it | table | Rights have one place. [Backend](backend.md#who-may-do-what) | built |
| `always` | What is true for each row | table | It holds for each row, whatever wrote it. [Tests](tests.md#assertions) | built |
| `partOf` | Points to a row and is removed with it | table | It changes rows without a right, so it stands where a person sees it. [Backend](backend.md#rows-that-point-to-rows) | built |
| `optional` | The value, or nothing | table, procedure, function, test, query | A bookmark outlives its team. [Backend](backend.md#rows-that-point-to-rows) | built |
| `private` | It gets into no log and no message, and goes out only where a return names it | table | What is private is decided once, and sticks to all that is made of it. [Functions](functions.md#private-values-and-secrets) | built |

### Steps

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `const` | Gives a value a name | procedure, function, test | TypeScript has it, so it is known | built |
| `if` | Does its block when the condition holds | procedure, function, test | TypeScript has it, so it is known | built |
| `return` | Ends with this result | procedure, function | TypeScript has it, so it is known | built |
| `save` | Stores a row | procedure, test | The plan of a write has to say each row. [Backend](backend.md#writes) | built |
| `saveOnce` | Stores a new row, unless one with the same unique fields is there | procedure | The same row can be asked for twice without an error. [Dictionary](dictionary.md#writing-and-the-rights-to) | built |
| `remove` | Deletes a row and its parts, as a step, a right or a promise | procedure, test | The right to the row is enough for its parts. [Backend](backend.md#rows-that-point-to-rows) | built |
| `expect` | A condition that has to be true | test | It fits the words there were already. Given, when and then would add more | built |

#### What goes to other places

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `notify` | Sends a message that is kept with the write | procedure | It is tried until it is out, so none is lost. [Dictionary](dictionary.md#everything-else-outside) | proposed |

### Rows

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `read` | One row, or nothing | procedure, test | The fields it is found by belong to one row at most, so a write can be decided on it. [Backend](backend.md#nothing-and-fields-that-are-unique) | built |
| `list` | The rows that fit | procedure, test | It always means the database. Without it nothing is asked there. [Functions](functions.md#lists) | built |
| `count` | How many rows fit | procedure, test | A list has a limit, so its length isn't all there are. [Functions](functions.md#lists) | built |
| `stream` | A list that stays open and up to date | procedure | On some screens something new arrives all the time. [Backend](backend.md#streams) | proposed |
| `new` | A row that isn't stored yet | procedure, test | It is known before the write, so it can be returned after it. [Backend](backend.md#the-shape-of-a-procedure) | built |
| `with` | A copy with other values in some fields | procedure, function, test | The row it came from stays as it was. [Backend](backend.md#copies-and-rows) | built |
| `pick` | These fields and no others | procedure, function, test | What goes out is seen at the place where it goes out | built |
| `where` | Which rows or items | role, procedure, function, test | It reads well without colors, and Prisma has it | built |
| `limit` | At most this many | procedure, function, test | Every list has a most, so a loop over it ends. [Backend](backend.md#it-always-ends) | built |

#### Order, lists and files

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `newest` | The latest first | procedure, test | None found | open |
| `of` | Stands between an item and its list | procedure, function, test | TypeScript has it, so it is known | built |
| `in` | True for one of a list | procedure, function, test | It is one word, and no symbol for it is common | built |
| `address` | Where a stored file can be fetched for a short time | procedure | It is made before the write, so nothing after it can fail. [Backend](backend.md#the-shape-of-a-procedure) | proposed |
| `copyFiles` | Copies files and gives the copies | procedure | A file belongs to one row, so a second row needs a copy. [Backend](backend.md#files) | proposed |

### Promises, answers and questions

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `gives` | The type of what comes back | function, query | It can't be worked out from a function that calls itself, or from code by hand. [Functions](functions.md#a-function-that-calls-itself) | built |
| `add` | Adds a row, as a right or as a promise of at most so many | procedure | Rights and promises are about the same three ways to write. [Backend](backend.md#the-rights) | built |
| `edit` | Changes a field or a row, as a right or as a promise | procedure | Each way to write has its own moment and its own row to look at. [Backend](backend.md#the-rights) | built |
| `Refused` | Not allowed, with the reason | procedure, test | A person reads why. [Dictionary](dictionary.md#answers) | built |
| `AlreadyDone` | This request was carried out before | test | Nobody gets from an old answer what they may no longer see. [Backend](backend.md#the-request-number) | built |
| `asks` | This person sends this request | test | It says who `me` is | built |
| `sends` | A message that is kept with the write | test | A message nobody expected is noticed. [Tests](tests.md#messages-and-comparing-answers) | proposed |

### Symbols

| Word | Meaning | Stands in | Reason | State |
| --- | --- | --- | --- | --- |
| `=` | Gives a name its value | procedure, function, test | It never compares, so the two can't be mixed up. [Backend](backend.md#names-and-symbols) | built |
| `==` | The same | table, role, procedure, function, test | It reads well without colors | built |
| `!=` | Not the same | table, role, procedure, function, test | It reads well without colors, and needs no space as `is not` does | built |
| `<`, `<=`, `>`, `>=` | Smaller or larger, or the same | table, procedure, function, test | They read well without colors | built |
| `&&` | Both | table, role, procedure, function, test | It reads well without colors | built |
| `\|\|` | One or both | table, procedure, function, test | It reads well without colors | built |
| `+` | Puts two of a kind together: numbers, texts or lists | procedure, function, test | It belongs to the basics of programming. [Dictionary](dictionary.md#numbers-texts-and-lists) | built |
| `*`, `/`, `%` | Times, divided by, and what is left over | procedure, function, test | It belongs to the basics of programming. [Dictionary](dictionary.md#numbers-texts-and-lists) | built |
| `-` | Takes one number from another, or puts it below zero | table, procedure, function, test, query | It belongs to the basics of programming. [Dictionary](dictionary.md#numbers-texts-and-lists) | built |

## The names

These are no words to the reader, only names that the checker knows. So none of them opens a block of its own.

### Lines and rights

| Name | Meaning | Reason | State |
| --- | --- | --- | --- |
| `who` | Who may ask a procedure that touches no table | It has no table whose rights it could follow. [Backend](backend.md#callers) | built |
| `fails` | What a person reads when a tool fails | A tool can fail in each procedure, and a person has to be told. [Backend](backend.md#what-a-program-means) | built |
| `only` | All that a procedure may write | A type can't say it. [Backend](backend.md#what-can-be-worked-out) | built |
| `atMost` | How many requests of one person to this procedure may be stored in a stretch of time | Their numbers are stored with the writes anyway, as [said above](#requests-and-what-screens-hear). [Backend](backend.md#what-counts) | built |
| `minute`, `hour`, `day` | The stretch of time behind `atMost` | None found | open |
| `reads` | The tables a query looks at | The language can't look inside, and screens have to hear of a change. [Backend](backend.md#screens-hear-of-changes) | proposed |
| `attach` | The right to point to a row | Whoever can point a share at a bookmark can give it away. [Backend](backend.md#the-rights) | built |
| `unique` | No two rows have the same in these fields | It is the one rule about several rows that two requests at once can't break. [Tests](tests.md#what-always-can-say) | built |

### Types

| Name | Meaning | Reason | State |
| --- | --- | --- | --- |
| `text`, `number` | A text and a whole number, each with its limits | How long a title should be, nobody but the author knows. [Backend](backend.md#what-can-be-worked-out) | built |
| `boolean` | True or false | TypeScript has it, so it is known | built |
| `time` | A moment | None found | open |
| `file` | A stored file | It lives outside the database, so it is no part of all or none. [Backend](backend.md#files) | proposed |
| `secret` | A text that opens its row, drawn by itself for each new row. Its name in a right is whoever sent it | A public link works for somebody without an account. [Backend](backend.md#callers) | built |
| `User` | The table of everyone with an account | Every domain uses it. [Domain](domain.md) | built |

### Values and functions

| Name | Meaning | Reason | State |
| --- | --- | --- | --- |
| `me` | Who asks | None found | open |
| `now` | When the request came in | It is the same everywhere in a request. [Dictionary](dictionary.md#everything-else-outside) | built |
| `Nothing` | No value | There is no null, and it has to be ruled out before use. [Dictionary](dictionary.md#values-that-are-always-there) | built |
| `true`, `false` | Yes and no | TypeScript has it, so it is known | built |
| `sum`, `first`, `rest`, `length`, `asText` | Work with a list, a text or a number | It belongs to the basics of programming. [Dictionary](dictionary.md#numbers-texts-and-lists) | built |
| `every` | True when the condition holds for each item | One procedure needs it, and nothing else can do it. [Dictionary](dictionary.md) | built |
| `call` | Asks a procedure of another Worker | What is more complex can stand in other code. [Backend](backend.md#what-it-is-for) | proposed |

### Lists and answers

| Name | Meaning | Reason | State |
| --- | --- | --- | --- |
| `rows` | What a list found | It stands beside `next`, since a list has a limit and there can be more. [Backend](backend.md#rows-opened-and-pages) | built |
| `next` | The place behind the last of these rows, or nothing at the end | It says whether there is more, and from where to go on. [Dictionary](dictionary.md#the-layer) | built |
| `after` | What the caller sends to get the rows behind a `next` | Each procedure that returns a list in pages takes it by itself, so none has to name it. [Backend](backend.md#rows-opened-and-pages) | built |
| `steps` | How many times its limit a stream gives | All that a screen shows comes from one answer. [Backend](backend.md#older-rows) | proposed |
| `Done` | It worked, and nothing is given back | A procedure always gives an answer. [Backend](backend.md#what-a-program-means) | built |
| `NotFound` | It isn't there, or the caller may not see it | The caller can't tell which. [Dictionary](dictionary.md#answers) | built |
| `SignedOut` | The caller has to sign in first | A stranger is told before anything is read. [Backend](backend.md#callers) | built |

### Only in tests

| Name | Meaning | Reason | State |
| --- | --- | --- | --- |
| `someone` | Each person in the table below | One question is asked by several people, always from the same rows. [Tests](tests.md#who-asks) | built |
| `visitor` | Somebody without an account | A row of `User` is always somebody with one. [Tests](tests.md#who-asks) | built |
| `again` | The last request once more | A reply can get lost, and then the screen sends the same again. [Tests](tests.md#what-asks-and-again-do) | built |
| `Worked` | All went well, whatever came back | In a table of people only the kind of answer counts. [Tests](tests.md#messages-and-comparing-answers) | built |

## What a block leaves out

Each block has its own words. A word that isn't named here can stand in it.

### What begins at the top of a file

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| table, role, procedure, function, test, query | `table`, `procedure`, `function`, `role`, `caller`, `enum`, `query` | Each has one name for the whole program, so it belongs to no block. [Domain](domain.md#names-that-are-free) | built |
| table, role, procedure, function, test, query | `use`, `test` | None found | open |
| table, procedure, function, test, query | `from`, `take` | The top of a file shows what it names from others. [Domain](domain.md#what-comes-along-and-other-names) | built |

### File

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| file | `const`, `if`, `return`, `save`, `saveOnce`, `remove`, `expect`, `given`, `notify`, `=` | A file can have any order, and steps go from top to bottom. [Domain](domain.md#names-that-are-free) | built |
| file | `read`, `list`, `count`, `stream`, `new`, `with`, `pick`, `where`, `limit`, `newest`, `of`, `in`, `each`, `address`, `copyFiles`, `asks`, `sends`, `Refused`, `AlreadyDone`, `to`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `\|\|`, `+`, `-`, `*`, `/`, `%` | They belong to a step or a type, and a file has none of its own. [Structure](structure.md#before-behind-and-between-values) | built |
| file | `can`, `always`, `partOf`, `optional`, `private`, `gives`, `add`, `edit` | Each says something about the table, function or procedure around it. [Structure](structure.md#every-word) | built |

### Table

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| table | `const`, `if`, `return`, `for`, `save`, `saveOnce`, `remove`, `notify`, `=`, `read`, `list`, `count`, `stream`, `new`, `with`, `pick`, `where`, `limit`, `newest`, `of`, `each`, `address`, `copyFiles`, `Refused`, `AlreadyDone`, `gives` | A table says who may do what with its rows. What happens stands in a procedure. [Backend](backend.md#what-it-is-for) | built |
| table | `add`, `edit` | Here they only name a right, under `can` and with a colon behind them. As a promise they stand behind `only`. [Backend](backend.md#the-rights) | built |
| table | `expect`, `given`, `asks`, `sends` | A table says what holds, and a test shows it. [Tests](tests.md) | built |
| table | `in`, `+`, `*`, `/`, `%` | None found | open |

### Role

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| role | `const`, `if`, `return`, `for`, `save`, `saveOnce`, `remove`, `notify`, `=`, `read`, `list`, `count`, `stream`, `new`, `with`, `pick`, `limit`, `newest`, `of`, `each`, `address`, `copyFiles`, `Refused`, `AlreadyDone`, `gives`, `add`, `edit` | A role is one lookup that asks for no rights, so it always ends. [Backend](backend.md#roles) | built |
| role | `expect`, `given`, `asks`, `sends`, `can`, `always`, `partOf`, `optional`, `private` | A role only looks up people, in one line. [Backend](backend.md#roles) | built |
| role | `in`, `to`, `<`, `<=`, `>`, `>=`, `\|\|`, `+`, `-`, `*`, `/`, `%` | None found | open |

### Procedure

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| procedure | `can`, `always`, `partOf`, `private` | Rights, and what holds for each row, stand on the table and nowhere else. [Backend](backend.md#who-may-do-what) | built |
| procedure | `gives` | A return names its fields, so what goes out is seen there | built |
| procedure | `expect`, `given`, `sends` | A test sets up and looks, and nobody of the app does that. [Tests](tests.md#what-a-test-may-do-that-a-procedure-cant) | built |
| procedure | `AlreadyDone` | The language gives this answer by itself when a number comes again. [Backend](backend.md#when-a-number-comes-again) | built |
| procedure | `asks` | None found | open |

### Function

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| function | `read`, `list`, `count`, `stream`, `new`, `newest`, `save`, `saveOnce`, `remove`, `notify`, `address`, `copyFiles`, `add`, `edit`, `asks`, `sends` | It touches nothing outside, so the same input always gives the same. [Functions](functions.md) | built |
| function | `can`, `always`, `partOf` | It reads and writes no table, so it has no rights to give. [Functions](functions.md) | built |
| function | `private` | The mark sticks to what is made of a value by itself. [Functions](functions.md#private-values-and-secrets) | built |
| function | `Refused`, `AlreadyDone` | It gives a value, and an answer is what a request gets. [Backend](backend.md#what-a-program-means) | built |
| function | `expect`, `given` | A test about a function stands beside it. [Functions](functions.md#tests) | built |
| function | `for` | None found | open |

### Test

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| test | `return` | It ends a procedure with an answer, and nobody asked the test. [Backend](backend.md#promises-and-steps) | built |
| test | `for` | None found | open |
| test | `saveOnce` | A test knows which rows are there | built |
| test | `add`, `edit` | What a test does itself needs no promise. [Tests](tests.md#what-a-test-may-do-that-a-procedure-cant) | built |
| test | `can`, `always`, `partOf`, `private`, `gives` | A test shows what the table and the function say. [Tests](tests.md) | built |
| test | `stream` | Each run of a stream is asked like a list, and that it runs again is the same for every program. [Tests](tests.md#a-stream-in-a-test) | proposed |
| test | `notify`, `address`, `copyFiles` | A test makes rows and looks, and a tool works only for a request. [Tests](tests.md#time-and-tools) | proposed |

### Query and change

| Block | Words | Reason | State |
| --- | --- | --- | --- |
| query | `can`, `always`, `partOf`, `private`, `const`, `if`, `return`, `for`, `save`, `saveOnce`, `remove`, `expect`, `given`, `notify`, `=`, `read`, `list`, `count`, `stream`, `new`, `with`, `pick`, `where`, `limit`, `newest`, `of`, `in`, `each`, `address`, `copyFiles`, `add`, `edit`, `Refused`, `AlreadyDone`, `asks`, `sends`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `\|\|`, `+`, `*`, `/`, `%` | The search itself is written in the tool, so a query has no steps. [Backend](backend.md#promises-and-steps) | proposed |
